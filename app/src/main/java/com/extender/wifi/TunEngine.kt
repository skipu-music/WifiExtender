package com.extender.wifi

import java.io.IOException
import java.io.InputStream
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.InetAddress
import java.net.InetSocketAddress
import java.net.Socket
import java.security.SecureRandom
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executors
import java.util.concurrent.LinkedBlockingQueue
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong

/** IPv4 / TCP / UDP / ICMP packet helpers (all multi-byte values are big endian). */
object Pkt {
    const val FIN = 0x01
    const val SYN = 0x02
    const val RST = 0x04
    const val PSH = 0x08
    const val ACK = 0x10
    const val MASK = 0xFFFFFFFFL

    fun u8(b: ByteArray, i: Int): Int = b[i].toInt() and 0xFF
    fun u16(b: ByteArray, i: Int): Int = (u8(b, i) shl 8) or u8(b, i + 1)
    fun u32(b: ByteArray, i: Int): Long = (u16(b, i).toLong() shl 16) or u16(b, i + 2).toLong()

    fun put16(b: ByteArray, i: Int, v: Int) {
        b[i] = (v ushr 8).toByte()
        b[i + 1] = v.toByte()
    }

    fun put32(b: ByteArray, i: Int, v: Long) {
        b[i] = (v ushr 24).toByte()
        b[i + 1] = (v ushr 16).toByte()
        b[i + 2] = (v ushr 8).toByte()
        b[i + 3] = v.toByte()
    }

    fun checksum(data: ByteArray, off: Int, len: Int, initial: Long): Int {
        var sum = initial
        var i = off
        var remaining = len
        while (remaining > 1) {
            sum += ((u8(data, i) shl 8) or u8(data, i + 1)).toLong()
            i += 2
            remaining -= 2
        }
        if (remaining > 0) sum += (u8(data, i) shl 8).toLong()
        while ((sum ushr 16) != 0L) sum = (sum and 0xFFFFL) + (sum ushr 16)
        return (sum.inv() and 0xFFFFL).toInt()
    }

    private fun pseudoSum(src: Long, dst: Long, proto: Int, length: Int): Long =
        (src ushr 16) + (src and 0xFFFFL) + (dst ushr 16) + (dst and 0xFFFFL) + proto + length

    private fun writeIpHeader(p: ByteArray, total: Int, proto: Int, src: Long, dst: Long) {
        p[0] = 0x45.toByte()
        p[1] = 0
        put16(p, 2, total)
        put16(p, 4, 0)
        put16(p, 6, 0x4000)
        p[8] = 64
        p[9] = proto.toByte()
        put16(p, 10, 0)
        put32(p, 12, src)
        put32(p, 16, dst)
        put16(p, 10, checksum(p, 0, 20, 0L))
    }

    fun buildTcp(
        src: Long, dst: Long, srcPort: Int, dstPort: Int,
        seq: Long, ack: Long, flags: Int, window: Int,
        payload: ByteArray?, pOff: Int, pLen: Int, mss: Int = 0
    ): ByteArray {
        val tcpHeader = if (mss > 0) 24 else 20
        val tcpLen = tcpHeader + pLen
        val total = 20 + tcpLen
        val p = ByteArray(total)
        writeIpHeader(p, total, 6, src, dst)
        val t = 20
        put16(p, t, srcPort)
        put16(p, t + 2, dstPort)
        put32(p, t + 4, seq and MASK)
        put32(p, t + 8, ack and MASK)
        p[t + 12] = ((tcpHeader / 4) shl 4).toByte()
        p[t + 13] = flags.toByte()
        put16(p, t + 14, window)
        put16(p, t + 16, 0)
        put16(p, t + 18, 0)
        if (mss > 0) {
            p[t + 20] = 2
            p[t + 21] = 4
            put16(p, t + 22, mss)
        }
        if (payload != null && pLen > 0) System.arraycopy(payload, pOff, p, t + tcpHeader, pLen)
        put16(p, t + 16, checksum(p, t, tcpLen, pseudoSum(src, dst, 6, tcpLen)))
        return p
    }

    fun buildUdp(src: Long, dst: Long, srcPort: Int, dstPort: Int, payload: ByteArray, pLen: Int): ByteArray {
        val udpLen = 8 + pLen
        val total = 20 + udpLen
        val p = ByteArray(total)
        writeIpHeader(p, total, 17, src, dst)
        val u = 20
        put16(p, u, srcPort)
        put16(p, u + 2, dstPort)
        put16(p, u + 4, udpLen)
        put16(p, u + 6, 0)
        System.arraycopy(payload, 0, p, u + 8, pLen)
        var c = checksum(p, u, udpLen, pseudoSum(src, dst, 17, udpLen))
        if (c == 0) c = 0xFFFF
        put16(p, u + 6, c)
        return p
    }

    /** ICMP "port unreachable" for [orig] (a full IPv4 packet of [origLen] bytes). */
    fun buildIcmpPortUnreachable(orig: ByteArray, origLen: Int): ByteArray {
        val ihl = (u8(orig, 0) and 0x0F) * 4
        val quote = minOf(origLen, ihl + 8)
        val total = 20 + 8 + quote
        val p = ByteArray(total)
        writeIpHeader(p, total, 1, u32(orig, 16), u32(orig, 12))
        p[20] = 3
        p[21] = 3
        System.arraycopy(orig, 0, p, 28, quote)
        put16(p, 22, checksum(p, 20, 8 + quote, 0L))
        return p
    }

    fun ipToString(ip: Long): String =
        "${(ip ushr 24) and 0xFF}.${(ip ushr 16) and 0xFF}.${(ip ushr 8) and 0xFF}.${ip and 0xFF}"
}

class TcpSession(
    val key: Long,
    val clientIp: Long,
    val clientPort: Int,
    val serverIp: Long,
    val serverPort: Int,
    val isn: Long,
    clientIsn: Long,
    val clientMss: Int
) {
    val lock = java.lang.Object()

    @Volatile var state = TunEngine.CONNECTING
    @Volatile var socket: Socket? = null
    @Volatile var rcvNxt: Long = (clientIsn + 1) and Pkt.MASK
    @Volatile var sndNxt: Long = 0L
    @Volatile var sndUna: Long = 0L
    @Volatile var clientWindow: Int = 65535
    @Volatile var clientFin = false
    @Volatile var serverFin = false
    @Volatile var lastAdvWindow = 65535
    @Volatile var lastActive = System.currentTimeMillis()

    val pendingBytes = AtomicInteger(0)
    val writeQueue = LinkedBlockingQueue<ByteArray>()
}

/**
 * Tiny user-space TCP/IP stack for the client phone's VPN interface.
 *  - TCP flows are terminated here and relayed through the extender's HTTP CONNECT proxy.
 *  - DNS (UDP 53) is relayed to the extender's DNS relay.
 *  - Any other UDP (e.g. QUIC) gets an ICMP "port unreachable" so apps fall back to TCP.
 * This class has no Android dependency.
 */
class TunEngine(
    private val reader: (ByteArray) -> Int,
    private val writer: (ByteArray) -> Unit,
    private val proxyHost: String,
    private val proxyPort: Int,
    private val dnsPort: Int,
    private val newSocket: () -> Socket,
    private val bindDatagram: (DatagramSocket) -> Unit
) {

    companion object {
        const val CONNECTING = 0
        const val ESTABLISHED = 1
        const val CLOSED = 2

        const val MTU = 9000
        const val MSS_OUT = MTU - 40
        private const val WINDOW_MAX = 65535
        private const val MIN_SEND = 2920
        private const val MAX_SESSIONS = 512
        private const val IDLE_MS = 300_000L
        private const val CONNECT_MS = 30_000L
        private val FIN_MARK = ByteArray(0)
    }

    val bytesUp = AtomicLong(0L)
    val bytesDown = AtomicLong(0L)
    val sessionCount: Int get() = sessions.size

    @Volatile private var running = true
    private val sessions = ConcurrentHashMap<Long, TcpSession>()
    private val pool = Executors.newCachedThreadPool()
    private val outLock = Any()
    private val random = SecureRandom()

    fun run() {
        val buf = ByteArray(65536)
        while (running) {
            val n = reader(buf)
            if (n < 0) break
            if (n == 0) continue
            try {
                handlePacket(buf, n)
            } catch (e: Exception) {
                // ignore malformed packets
            }
        }
        stop()
    }

    fun stop() {
        running = false
        for (s in sessions.values.toList()) closeSession(s, false)
        pool.shutdownNow()
    }

    fun sweep() {
        val now = System.currentTimeMillis()
        for (s in sessions.values.toList()) {
            val idle = now - s.lastActive
            if ((s.state == CONNECTING && idle > CONNECT_MS) || idle > IDLE_MS) closeSession(s, true)
        }
    }

    // ------------------------------------------------------------------ output

    private fun send(p: ByteArray) {
        try {
            synchronized(outLock) { writer(p) }
        } catch (e: IOException) {
            running = false
        }
    }

    // ------------------------------------------------------------------- input

    private fun handlePacket(buf: ByteArray, n: Int) {
        if (n < 20) return
        if ((Pkt.u8(buf, 0) ushr 4) != 4) return
        val ihl = (Pkt.u8(buf, 0) and 0x0F) * 4
        if (ihl < 20 || n < ihl) return
        val totalLen = Pkt.u16(buf, 2)
        val len = if (totalLen in ihl..n) totalLen else n
        if ((Pkt.u16(buf, 6) and 0x3FFF) != 0) return // fragments are not supported
        val proto = Pkt.u8(buf, 9)
        val src = Pkt.u32(buf, 12)
        val dst = Pkt.u32(buf, 16)
        when (proto) {
            6 -> handleTcp(buf, ihl, len, src, dst)
            17 -> handleUdp(buf, ihl, len, src, dst)
            else -> {}
        }
    }

    private fun handleUdp(buf: ByteArray, ihl: Int, len: Int, src: Long, dst: Long) {
        if (len < ihl + 8) return
        val srcPort = Pkt.u16(buf, ihl)
        val dstPort = Pkt.u16(buf, ihl + 2)
        val udpLen = Pkt.u16(buf, ihl + 4)
        val payloadOff = ihl + 8
        val payloadLen = minOf(udpLen - 8, len - payloadOff)
        if (payloadLen < 0) return
        if (dstPort == 53) {
            val query = buf.copyOfRange(payloadOff, payloadOff + payloadLen)
            try {
                pool.execute { relayDns(src, srcPort, dst, query) }
            } catch (e: Exception) {
                // pool closed
            }
        } else {
            send(Pkt.buildIcmpPortUnreachable(buf, len))
        }
    }

    private fun relayDns(clientIp: Long, clientPort: Int, serverIp: Long, query: ByteArray) {
        val socket = DatagramSocket()
        try {
            bindDatagram(socket)
            socket.soTimeout = 5000
            val target = InetAddress.getByName(proxyHost)
            socket.send(DatagramPacket(query, query.size, target, dnsPort))
            val reply = ByteArray(4096)
            val packet = DatagramPacket(reply, reply.size)
            socket.receive(packet)
            send(Pkt.buildUdp(serverIp, clientIp, 53, clientPort, reply, packet.length))
        } catch (e: IOException) {
            // no answer
        } finally {
            socket.close()
        }
    }

    private fun handleTcp(buf: ByteArray, ihl: Int, len: Int, src: Long, dst: Long) {
        if (len < ihl + 20) return
        val t = ihl
        val srcPort = Pkt.u16(buf, t)
        val dstPort = Pkt.u16(buf, t + 2)
        val seq = Pkt.u32(buf, t + 4)
        val ack = Pkt.u32(buf, t + 8)
        val dataOff = (Pkt.u8(buf, t + 12) ushr 4) * 4
        val flags = Pkt.u8(buf, t + 13)
        val window = Pkt.u16(buf, t + 14)
        if (dataOff < 20 || t + dataOff > len) return
        val payloadOff = t + dataOff
        val payloadLen = len - payloadOff
        val key = (dst shl 32) or (srcPort.toLong() shl 16) or dstPort.toLong()
        val s = sessions[key]

        if ((flags and Pkt.SYN) != 0 && (flags and Pkt.ACK) == 0) {
            if (s != null) {
                if (s.state == ESTABLISHED && s.sndUna == s.isn) sendSynAck(s)
                return
            }
            if (sessions.size >= MAX_SESSIONS) {
                sendResetFor(src, srcPort, dst, dstPort, seq, ack, flags, payloadLen)
                return
            }
            val mss = parseMss(buf, t + 20, t + dataOff)
            val isn = random.nextInt().toLong() and Pkt.MASK
            val ns = TcpSession(key, src, srcPort, dst, dstPort, isn, seq, if (mss > 0) minOf(mss, MSS_OUT) else 1360)
            sessions[key] = ns
            try {
                pool.execute { connectUpstream(ns) }
            } catch (e: Exception) {
                sessions.remove(key)
            }
            return
        }

        if (s == null) {
            if ((flags and Pkt.RST) == 0) sendResetFor(src, srcPort, dst, dstPort, seq, ack, flags, payloadLen)
            return
        }

        s.lastActive = System.currentTimeMillis()
        if ((flags and Pkt.RST) != 0) {
            closeSession(s, false)
            return
        }
        if (s.state != ESTABLISHED) return

        if ((flags and Pkt.ACK) != 0) {
            synchronized(s.lock) {
                val adv = (ack - s.sndUna) and Pkt.MASK
                val outstanding = (s.sndNxt - s.sndUna) and Pkt.MASK
                if (adv >= 1L && adv <= outstanding) s.sndUna = ack
                s.clientWindow = window
                s.lock.notifyAll()
            }
        }

        if (payloadLen > 0) {
            val behind = (s.rcvNxt - seq) and Pkt.MASK
            var skip = 0
            if (behind != 0L) {
                if (behind < 0x80000000L) {
                    if (behind >= payloadLen) {
                        sendAck(s)
                        return
                    }
                    skip = behind.toInt()
                } else {
                    sendAck(s)
                    return
                }
            }
            val take = payloadLen - skip
            val data = buf.copyOfRange(payloadOff + skip, payloadOff + skip + take)
            s.rcvNxt = (s.rcvNxt + take) and Pkt.MASK
            s.pendingBytes.addAndGet(take)
            s.writeQueue.offer(data)
            sendAck(s)
        }

        if ((flags and Pkt.FIN) != 0) {
            val finSeq = (seq + payloadLen) and Pkt.MASK
            if (finSeq == s.rcvNxt && !s.clientFin) {
                s.clientFin = true
                s.rcvNxt = (s.rcvNxt + 1) and Pkt.MASK
                s.writeQueue.offer(FIN_MARK)
                sendAck(s)
            } else if (s.clientFin) {
                sendAck(s)
            }
        }

        if (s.clientFin && s.serverFin && s.sndUna == s.sndNxt) closeSession(s, false)
    }

    private fun parseMss(buf: ByteArray, start: Int, end: Int): Int {
        var i = start
        while (i < end) {
            val kind = Pkt.u8(buf, i)
            if (kind == 0) break
            if (kind == 1) {
                i++
                continue
            }
            if (i + 1 >= end) break
            val optLen = Pkt.u8(buf, i + 1)
            if (optLen < 2) break
            if (kind == 2 && optLen == 4 && i + 4 <= end) return Pkt.u16(buf, i + 2)
            i += optLen
        }
        return 0
    }

    // ---------------------------------------------------------------- sessions

    private fun connectUpstream(s: TcpSession) {
        var sock: Socket? = null
        try {
            val created = newSocket()
            sock = created
            created.connect(InetSocketAddress(proxyHost, proxyPort), 8000)
            created.tcpNoDelay = true
            created.soTimeout = 15000
            val target = Pkt.ipToString(s.serverIp) + ":" + s.serverPort
            val out = created.getOutputStream()
            out.write("CONNECT $target HTTP/1.1\r\nHost: $target\r\n\r\n".toByteArray(Charsets.ISO_8859_1))
            out.flush()
            val header = readHeader(created.getInputStream())
            if (!header.startsWith("HTTP/1.1 200") && !header.startsWith("HTTP/1.0 200")) {
                throw IOException("proxy refused")
            }
            created.soTimeout = 0
            if (s.state == CLOSED) {
                created.close()
                return
            }
            s.socket = created
            s.sndUna = s.isn
            s.sndNxt = (s.isn + 1) and Pkt.MASK
            s.state = ESTABLISHED
            s.lastActive = System.currentTimeMillis()
            pool.execute { clientToServer(s) }
            sendSynAck(s)
            pool.execute { serverToClient(s) }
        } catch (e: Exception) {
            try {
                sock?.close()
            } catch (_: IOException) {
            }
            closeSession(s, true)
        }
    }

    private fun readHeader(input: InputStream): String {
        val sb = StringBuilder()
        var state = 0
        while (sb.length < 8192) {
            val b = input.read()
            if (b < 0) throw IOException("eof")
            sb.append(b.toChar())
            state = when {
                b == 13 && (state == 0 || state == 2) -> state + 1
                b == 10 && (state == 1 || state == 3) -> state + 1
                b == 13 -> 1
                else -> 0
            }
            if (state == 4) return sb.toString()
        }
        throw IOException("header too large")
    }

    private fun clientToServer(s: TcpSession) {
        val sock = s.socket ?: return
        try {
            val out = sock.getOutputStream()
            while (true) {
                val chunk = s.writeQueue.take()
                if (chunk === FIN_MARK) {
                    if (s.state != CLOSED) {
                        try {
                            sock.shutdownOutput()
                        } catch (_: IOException) {
                        }
                    }
                    break
                }
                if (s.state == CLOSED) break
                out.write(chunk)
                bytesUp.addAndGet(chunk.size.toLong())
                s.lastActive = System.currentTimeMillis()
                val pending = s.pendingBytes.addAndGet(-chunk.size)
                if (s.lastAdvWindow < 16384 && (WINDOW_MAX - pending) >= 16384) sendAck(s)
            }
        } catch (e: IOException) {
            closeSession(s, true)
        } catch (e: InterruptedException) {
            // shutting down
        }
    }

    private fun serverToClient(s: TcpSession) {
        val sock = s.socket ?: return
        val buf = ByteArray(minOf(MSS_OUT, s.clientMss))
        try {
            val input = sock.getInputStream()
            while (s.state != CLOSED && running) {
                var room = 0L
                synchronized(s.lock) {
                    while (s.state != CLOSED && running) {
                        val inflight = (s.sndNxt - s.sndUna) and Pkt.MASK
                        room = s.clientWindow.toLong() - inflight
                        val need = minOf(MIN_SEND.toLong(), maxOf(1L, s.clientWindow.toLong()))
                        if (room >= need) break
                        s.lock.wait(250)
                    }
                }
                if (s.state == CLOSED || !running) return
                val want = minOf(buf.size.toLong(), room).toInt()
                val n = input.read(buf, 0, want)
                if (n < 0) break
                if (n == 0) continue
                val seq = s.sndNxt
                s.sndNxt = (seq + n) and Pkt.MASK
                send(
                    Pkt.buildTcp(
                        s.serverIp, s.clientIp, s.serverPort, s.clientPort,
                        seq, s.rcvNxt, Pkt.ACK or Pkt.PSH, currentWindow(s), buf, 0, n
                    )
                )
                bytesDown.addAndGet(n.toLong())
                s.lastActive = System.currentTimeMillis()
            }
            if (s.state != CLOSED) sendFin(s)
        } catch (e: IOException) {
            closeSession(s, true)
        } catch (e: InterruptedException) {
            // shutting down
        }
    }

    private fun currentWindow(s: TcpSession): Int =
        (WINDOW_MAX - s.pendingBytes.get()).coerceIn(0, WINDOW_MAX)

    private fun sendSynAck(s: TcpSession) {
        send(
            Pkt.buildTcp(
                s.serverIp, s.clientIp, s.serverPort, s.clientPort,
                s.isn, s.rcvNxt, Pkt.SYN or Pkt.ACK, WINDOW_MAX, null, 0, 0, MSS_OUT
            )
        )
    }

    private fun sendAck(s: TcpSession) {
        val win = currentWindow(s)
        s.lastAdvWindow = win
        send(
            Pkt.buildTcp(
                s.serverIp, s.clientIp, s.serverPort, s.clientPort,
                s.sndNxt, s.rcvNxt, Pkt.ACK, win, null, 0, 0
            )
        )
    }

    private fun sendFin(s: TcpSession) {
        val seq = s.sndNxt
        s.sndNxt = (seq + 1) and Pkt.MASK
        s.serverFin = true
        send(
            Pkt.buildTcp(
                s.serverIp, s.clientIp, s.serverPort, s.clientPort,
                seq, s.rcvNxt, Pkt.FIN or Pkt.ACK, currentWindow(s), null, 0, 0
            )
        )
    }

    private fun sendRst(s: TcpSession) {
        send(
            Pkt.buildTcp(
                s.serverIp, s.clientIp, s.serverPort, s.clientPort,
                s.sndNxt, s.rcvNxt, Pkt.RST or Pkt.ACK, 0, null, 0, 0
            )
        )
    }

    private fun sendResetFor(
        src: Long, srcPort: Int, dst: Long, dstPort: Int,
        seq: Long, ack: Long, flags: Int, payloadLen: Int
    ) {
        val p = if ((flags and Pkt.ACK) != 0) {
            Pkt.buildTcp(dst, src, dstPort, srcPort, ack, 0L, Pkt.RST, 0, null, 0, 0)
        } else {
            val extra = if ((flags and (Pkt.SYN or Pkt.FIN)) != 0) 1 else 0
            Pkt.buildTcp(dst, src, dstPort, srcPort, 0L, (seq + payloadLen + extra) and Pkt.MASK, Pkt.RST or Pkt.ACK, 0, null, 0, 0)
        }
        send(p)
    }

    private fun closeSession(s: TcpSession, sendReset: Boolean) {
        synchronized(s.lock) {
            if (s.state == CLOSED) return
            s.state = CLOSED
            s.lock.notifyAll()
        }
        sessions.remove(s.key)
        if (sendReset && running) sendRst(s)
        try {
            s.socket?.close()
        } catch (_: IOException) {
        }
        s.writeQueue.offer(FIN_MARK)
    }
}
