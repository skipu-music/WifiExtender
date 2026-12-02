package com.extender.wifi

import android.net.ConnectivityManager
import android.net.Network
import android.net.NetworkCapabilities
import java.io.BufferedInputStream
import java.io.ByteArrayOutputStream
import java.io.IOException
import java.io.InputStream
import java.io.OutputStream
import java.net.Inet4Address
import java.net.InetAddress
import java.net.InetSocketAddress
import java.net.ServerSocket
import java.net.Socket
import java.util.Collections
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executors
import java.util.concurrent.RejectedExecutionException
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong

/** Finds the router's Wi-Fi network (never the Wi-Fi Direct interface). */
class UpstreamSelector(private val cm: ConnectivityManager) {

    @Suppress("DEPRECATION")
    fun pick(): Network? {
        for (network in cm.allNetworks) {
            val caps = cm.getNetworkCapabilities(network) ?: continue
            if (!caps.hasTransport(NetworkCapabilities.TRANSPORT_WIFI)) continue
            if (!caps.hasCapability(NetworkCapabilities.NET_CAPABILITY_INTERNET)) continue
            val iface = cm.getLinkProperties(network)?.interfaceName ?: ""
            if (iface.contains("p2p")) continue
            return network
        }
        return null
    }

    fun label(network: Network): String =
        cm.getLinkProperties(network)?.interfaceName ?: "wlan"
}

/**
 * Small HTTP / HTTPS (CONNECT) proxy. Every outgoing connection is bound to the
 * router's Wi-Fi network, so traffic from the Wi-Fi Direct clients goes out via the router.
 */
class ProxyServer(private val selector: UpstreamSelector) {

    val bytesUp = AtomicLong(0L)
    val bytesDown = AtomicLong(0L)
    val active = AtomicInteger(0)

    private val pool = Executors.newCachedThreadPool()
    private val openSockets: MutableSet<Socket> =
        Collections.newSetFromMap(ConcurrentHashMap<Socket, Boolean>())

    @Volatile
    private var running = false
    private var server: ServerSocket? = null

    @Throws(IOException::class)
    fun start(bindAddress: InetAddress, port: Int) {
        val s = ServerSocket()
        try {
            s.reuseAddress = true
            s.bind(InetSocketAddress(bindAddress, port))
        } catch (e: IOException) {
            try {
                s.close()
            } catch (_: IOException) {
            }
            throw e
        }
        server = s
        running = true
        pool.execute { acceptLoop(s) }
    }

    fun stop() {
        running = false
        try {
            server?.close()
        } catch (_: IOException) {
        }
        for (socket in openSockets.toList()) closeQuietly(socket)
        pool.shutdownNow()
    }

    private fun acceptLoop(s: ServerSocket) {
        while (running) {
            val client = try {
                s.accept()
            } catch (e: IOException) {
                break
            }
            try {
                pool.execute { handleClient(client) }
            } catch (e: RejectedExecutionException) {
                closeQuietly(client)
                break
            }
        }
    }

    private fun handleClient(client: Socket) {
        openSockets.add(client)
        active.incrementAndGet()
        var upstream: Socket? = null
        try {
            client.soTimeout = IDLE_TIMEOUT_MS
            client.tcpNoDelay = true
            val input = BufferedInputStream(client.getInputStream(), 16384)
            val output = client.getOutputStream()

            val headerBytes = readHeaderBlock(input) ?: return
            val lines = String(headerBytes, Charsets.ISO_8859_1).split("\r\n")
            val parts = lines[0].split(" ")
            if (parts.size < 3) {
                writeStatus(output, 400, "Bad Request")
                return
            }
            val method = parts[0]
            val target = parts[1]
            val version = parts[2]

            if (method.equals("CONNECT", ignoreCase = true)) {
                val hostPort = parseHostPort(target, 443)
                if (hostPort == null) {
                    writeStatus(output, 400, "Bad Request")
                    return
                }
                val up = try {
                    openUpstream(hostPort.first, hostPort.second)
                } catch (e: IOException) {
                    writeStatus(output, 502, "Bad Gateway")
                    return
                }
                upstream = up
                openSockets.add(up)
                output.write("HTTP/1.1 200 Connection Established\r\n\r\n".toByteArray(Charsets.ISO_8859_1))
                output.flush()
                relay(client, input, up)
            } else if (target.startsWith("http://", ignoreCase = true)) {
                val rest = target.substring(7)
                val slash = rest.indexOf('/')
                val hostPortText = if (slash < 0) rest else rest.substring(0, slash)
                val path = if (slash < 0) "/" else rest.substring(slash)
                val hostPort = parseHostPort(hostPortText, 80)
                if (hostPort == null) {
                    writeStatus(output, 400, "Bad Request")
                    return
                }
                val up = try {
                    openUpstream(hostPort.first, hostPort.second)
                } catch (e: IOException) {
                    writeStatus(output, 502, "Bad Gateway")
                    return
                }
                upstream = up
                openSockets.add(up)

                val sb = StringBuilder()
                sb.append(method).append(' ').append(path).append(' ').append(version).append("\r\n")
                for (i in 1 until lines.size) {
                    val line = lines[i]
                    if (line.isEmpty()) continue
                    val name = line.substringBefore(':').trim().lowercase()
                    if (name == "proxy-connection" || name == "proxy-authorization" ||
                        name == "connection" || name == "keep-alive"
                    ) continue
                    sb.append(line).append("\r\n")
                }
                sb.append("Connection: close\r\n\r\n")
                val upOut = up.getOutputStream()
                upOut.write(sb.toString().toByteArray(Charsets.ISO_8859_1))
                upOut.flush()
                relay(client, input, up)
            } else {
                writeStatus(output, 200, "OK - Wi-Fi Extender proxy is running")
            }
        } catch (e: IOException) {
            // connection ended
        } finally {
            closeQuietly(client)
            upstream?.let { closeQuietly(it) }
            openSockets.remove(client)
            upstream?.let { openSockets.remove(it) }
            active.decrementAndGet()
        }
    }

    private fun openUpstream(host: String, port: Int): Socket {
        val network = selector.pick() ?: throw IOException("no wifi network")
        val addresses = network.getAllByName(host).sortedBy { if (it is Inet4Address) 0 else 1 }
        var last: IOException? = null
        for (address in addresses) {
            val socket = network.socketFactory.createSocket()
            try {
                socket.connect(InetSocketAddress(address, port), CONNECT_TIMEOUT_MS)
                socket.tcpNoDelay = true
                socket.soTimeout = IDLE_TIMEOUT_MS
                return socket
            } catch (e: IOException) {
                last = e
                closeQuietly(socket)
            }
        }
        throw last ?: IOException("no address")
    }

    private fun relay(client: Socket, clientIn: InputStream, upstream: Socket) {
        val upstreamWriter = pool.submit(Runnable {
            copy(clientIn, upstream.getOutputStream(), true)
            try {
                upstream.shutdownOutput()
            } catch (_: IOException) {
            }
        })
        copy(upstream.getInputStream(), client.getOutputStream(), false)
        try {
            client.shutdownOutput()
        } catch (_: IOException) {
        }
        try {
            upstreamWriter.get(5, TimeUnit.SECONDS)
        } catch (_: Exception) {
        }
    }

    private fun copy(input: InputStream, output: OutputStream, upload: Boolean) {
        val buffer = ByteArray(COPY_BUFFER)
        try {
            while (true) {
                val n = input.read(buffer)
                if (n < 0) break
                output.write(buffer, 0, n)
                if (upload) bytesUp.addAndGet(n.toLong()) else bytesDown.addAndGet(n.toLong())
            }
        } catch (_: IOException) {
        }
    }

    private fun readHeaderBlock(input: InputStream): ByteArray? {
        val out = ByteArrayOutputStream()
        var state = 0
        while (out.size() < MAX_HEADER_BYTES) {
            val b = input.read()
            if (b < 0) return null
            out.write(b)
            state = when {
                b == 13 && (state == 0 || state == 2) -> state + 1
                b == 10 && (state == 1 || state == 3) -> state + 1
                b == 13 -> 1
                else -> 0
            }
            if (state == 4) return out.toByteArray()
        }
        return null
    }

    private fun parseHostPort(text: String, defaultPort: Int): Pair<String, Int>? {
        if (text.isEmpty()) return null
        if (text.startsWith("[")) {
            val end = text.indexOf(']')
            if (end < 0) return null
            val host = text.substring(1, end)
            var port = defaultPort
            if (text.length > end + 2 && text[end + 1] == ':') {
                port = text.substring(end + 2).toIntOrNull() ?: return null
            }
            return Pair(host, port)
        }
        val idx = text.lastIndexOf(':')
        if (idx < 0) return Pair(text, defaultPort)
        val port = text.substring(idx + 1).toIntOrNull() ?: return null
        val host = text.substring(0, idx)
        if (host.isEmpty() || port !in 1..65535) return null
        return Pair(host, port)
    }

    private fun writeStatus(out: OutputStream, code: Int, text: String) {
        val body = "$code $text\r\n"
        val response = "HTTP/1.1 $code $text\r\n" +
            "Content-Type: text/plain\r\n" +
            "Content-Length: ${body.length}\r\n" +
            "Connection: close\r\n\r\n" + body
        try {
            out.write(response.toByteArray(Charsets.ISO_8859_1))
            out.flush()
        } catch (_: IOException) {
        }
    }

    private fun closeQuietly(socket: Socket) {
        try {
            socket.close()
        } catch (_: IOException) {
        }
    }

    companion object {
        private const val IDLE_TIMEOUT_MS = 180_000
        private const val CONNECT_TIMEOUT_MS = 15_000
        private const val MAX_HEADER_BYTES = 65_536
        private const val COPY_BUFFER = 65_536
    }
}
