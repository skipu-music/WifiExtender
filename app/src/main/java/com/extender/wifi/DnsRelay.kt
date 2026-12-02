package com.extender.wifi

import android.net.ConnectivityManager
import android.net.Network
import java.io.IOException
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.Inet4Address
import java.net.InetAddress
import java.net.InetSocketAddress
import java.util.concurrent.Executors
import java.util.concurrent.RejectedExecutionException

/**
 * Small DNS forwarder (UDP) with a short-lived cache. The client phones' VPN sends
 * DNS queries here; answers are fetched through the router's Wi-Fi network.
 */
class DnsRelay(
    private val cm: ConnectivityManager,
    private val selector: UpstreamSelector
) {

    private class CacheEntry(val response: ByteArray, val expiresAt: Long)

    private val pool = Executors.newCachedThreadPool()
    private val cache = object : LinkedHashMap<String, CacheEntry>(256, 0.75f, true) {
        override fun removeEldestEntry(eldest: MutableMap.MutableEntry<String, CacheEntry>?): Boolean =
            size > MAX_CACHE
    }

    @Volatile
    private var running = false
    private var socket: DatagramSocket? = null

    @Throws(IOException::class)
    fun start(bindAddress: InetAddress, port: Int) {
        val s = DatagramSocket(InetSocketAddress(bindAddress, port))
        socket = s
        running = true
        pool.execute { loop(s) }
    }

    fun stop() {
        running = false
        try {
            socket?.close()
        } catch (_: Exception) {
        }
        pool.shutdownNow()
    }

    private fun loop(s: DatagramSocket) {
        val buf = ByteArray(4096)
        while (running) {
            val packet = DatagramPacket(buf, buf.size)
            try {
                s.receive(packet)
            } catch (e: IOException) {
                break
            }
            val query = buf.copyOfRange(packet.offset, packet.offset + packet.length)
            val from = packet.address
            val fromPort = packet.port
            try {
                pool.execute { answer(s, query, from, fromPort) }
            } catch (e: RejectedExecutionException) {
                break
            }
        }
    }

    private fun answer(s: DatagramSocket, query: ByteArray, to: InetAddress, port: Int) {
        if (query.size < 12) return
        val key = String(query, 2, query.size - 2, Charsets.ISO_8859_1)
        val now = System.currentTimeMillis()

        val hit = synchronized(cache) { cache[key] }
        if (hit != null && hit.expiresAt > now) {
            val response = hit.response.copyOf()
            response[0] = query[0]
            response[1] = query[1]
            try {
                s.send(DatagramPacket(response, response.size, to, port))
            } catch (_: IOException) {
            }
            return
        }

        val network = selector.pick() ?: return
        for (server in upstreamServers(network)) {
            val upstream = DatagramSocket()
            try {
                network.bindSocket(upstream)
                upstream.soTimeout = 2500
                upstream.send(DatagramPacket(query, query.size, server, 53))
                val reply = ByteArray(4096)
                val replyPacket = DatagramPacket(reply, reply.size)
                upstream.receive(replyPacket)
                val length = replyPacket.length
                s.send(DatagramPacket(reply, length, to, port))
                if (cacheable(reply, length)) {
                    val copy = reply.copyOf(length)
                    synchronized(cache) { cache[key] = CacheEntry(copy, now + CACHE_TTL_MS) }
                }
                return
            } catch (_: IOException) {
                // try the next server
            } finally {
                upstream.close()
            }
        }
    }

    private fun cacheable(reply: ByteArray, length: Int): Boolean {
        if (length < 12) return false
        val truncated = (reply[2].toInt() and 0x02) != 0
        val rcode = reply[3].toInt() and 0x0F
        val answers = ((reply[6].toInt() and 0xFF) shl 8) or (reply[7].toInt() and 0xFF)
        return !truncated && rcode == 0 && answers > 0
    }

    private fun upstreamServers(network: Network): List<InetAddress> {
        val list = ArrayList<InetAddress>()
        val servers = cm.getLinkProperties(network)?.dnsServers
        if (servers != null) {
            for (server in servers) if (server is Inet4Address) list.add(server)
        }
        list.add(InetAddress.getByName("8.8.8.8"))
        list.add(InetAddress.getByName("1.1.1.1"))
        return list
    }

    companion object {
        private const val MAX_CACHE = 512
        private const val CACHE_TTL_MS = 30_000L
    }
}
