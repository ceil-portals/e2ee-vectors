// Copyright (c) 2026 ceil.dev
// SPDX-License-Identifier: MIT

// A second implementation of the key texts and the messages, written from their description, with CryptoKit
// only. It makes every message of vectors.json itself and compares the bytes, and it checks what each input is refused by.
// Run: swiftc swift-check.swift -o swift-check && ./swift-check vectors.json
import Foundation
import CryptoKit
typealias Priv = Curve25519.KeyAgreement.PrivateKey
typealias Pub = Curve25519.KeyAgreement.PublicKey
/// The check that refuses a key text or a message.
enum Refusal: String, Error { case size, counter, zero, authentication, canonical, own, text }
extension Data {
  init(hex: String) { self.init(); var i = hex.startIndex
    while i < hex.endIndex { let j = hex.index(i, offsetBy: 2); append(UInt8(hex[i..<j], radix: 16)!); i = j } }
  var hex: String { map { String(format: "%02x", $0) }.joined() }
}
func hash(_ d: Data) -> Data { Data(SHA256.hash(data: d)) }
func hmac(_ k: Data, _ d: Data) -> Data { Data(HMAC<SHA256>.authenticationCode(for: d, using: SymmetricKey(data: k))) }
func hkdf(_ ck: Data, _ ikm: Data) -> (Data, Data) {
  let t = hmac(ck, ikm); let a = hmac(t, Data([1])); return (a, hmac(t, a + Data([2]))) }
func bigEndian(_ n: UInt64) -> Data { Data(stride(from: 56, through: 0, by: -8).map { UInt8(truncatingIfNeeded: n >> UInt64($0)) }) }
func nonce(_ n: UInt64) -> AES.GCM.Nonce { try! AES.GCM.Nonce(data: Data(count: 4) + bigEndian(n)) }
func encrypt(_ k: Data, _ n: UInt64, _ ad: Data, _ p: Data) -> Data {
  let b = try! AES.GCM.seal(p, using: SymmetricKey(data: k), nonce: nonce(n), authenticating: ad); return b.ciphertext + b.tag }
func decrypt(_ k: Data, _ n: UInt64, _ ad: Data, _ c: Data) throws -> Data {
  guard c.count >= 16 else { throw Refusal.size }
  let b = try AES.GCM.SealedBox(nonce: nonce(n), ciphertext: Data(c.dropLast(16)), tag: Data(c.suffix(16)))
  do { return try AES.GCM.open(b, using: SymmetricKey(data: k), authenticating: ad) }
  catch CryptoKitError.authenticationFailure { throw Refusal.authentication } }
/// X25519, with the comparison of the result with 32 zero bytes. CryptoKit throws where the result is 32 zero bytes, so its error is turned
/// back into that result first. The error has the value -7 for every key of low order. CryptoKit does not document the
/// value, and any other error is not caught. `off` skips the check it names, here and below.
func dh(_ a: Priv, _ b: Data, off: Refusal? = nil) throws -> Data {
  var shared = Data(count: 32)
  do { shared = try a.sharedSecretFromKeyAgreement(with: Pub(rawRepresentation: b)).withUnsafeBytes { Data($0) } }
  catch CryptoKitError.underlyingCoreCryptoError(error: -7) { }
  if off != .zero && shared == Data(count: 32) { throw Refusal.zero }
  return shared }
/// A canonical key, by the bytes: byte 31 is at most 7f, and the key is not one of the 19 values from 2^255 - 19 up.
func canonical(_ key: Data) -> Bool {
  let b = [UInt8](key)
  guard b.count == 32, b[31] <= 0x7f else { return false }
  return b[31] < 0x7f || b[0] < 0xed || b[1...30].contains { $0 != 0xff } }
struct Sym {
  var h: Data, ck: Data, k = Data(), n: UInt64 = 0
  init(_ name: String) { let b = Data(name.utf8); h = b.count <= 32 ? b + Data(count: 32 - b.count) : hash(b); ck = h }
  mutating func mixHash(_ d: Data) { h = hash(h + d) }
  mutating func mixKey(_ d: Data) { (ck, k) = hkdf(ck, d); n = 0 }
  mutating func enc(_ p: Data) -> Data { let c = encrypt(k, n, h, p); n += 1; mixHash(c); return c }
  mutating func dec(_ c: Data) throws -> Data { let p = try decrypt(k, n, h, c); n += 1; mixHash(c); return p }
  func split() -> (Data, Data) { hkdf(ck, Data()) }
}
func start(_ pro: Data, _ rs: Data) -> Sym { var s = Sym("Noise_IK_25519_AESGCM_SHA256"); s.mixHash(pro); s.mixHash(rs); return s }
func writeInit(_ s: inout Sym, _ si: Priv, _ e: Priv, _ rs: Data) throws -> Data {
  let ep = e.publicKey.rawRepresentation; s.mixHash(ep); s.mixKey(try dh(e, rs))
  let a = s.enc(si.publicKey.rawRepresentation); s.mixKey(try dh(si, rs)); return Data([1]) + ep + a + s.enc(Data()) }
func readInit(_ s: inout Sym, _ m: Data, _ sr: Priv, off: Refusal? = nil) throws -> (re: Data, rs: Data) {
  guard off == .size || m.count == 97 && m.first == 1 else { throw Refusal.size }
  let b = Data(m.dropFirst()); let re = Data(b[0..<32]); s.mixHash(re); s.mixKey(try dh(sr, re, off: off))
  let rs = try s.dec(Data(b[32..<80])); s.mixKey(try dh(sr, rs, off: off)); _ = try s.dec(Data(b[80...]))
  if off != .canonical && !canonical(rs) { throw Refusal.canonical }
  if off != .own && rs == sr.publicKey.rawRepresentation { throw Refusal.own }
  return (re, rs) }
func writeResp(_ s: inout Sym, _ e: Priv, _ re: Data, _ rs: Data) throws -> Data {
  let ep = e.publicKey.rawRepresentation; s.mixHash(ep); s.mixKey(try dh(e, re)); s.mixKey(try dh(e, rs))
  return Data([2]) + ep + s.enc(Data()) }
func readResp(_ s: inout Sym, _ m: Data, _ e: Priv, _ si: Priv, off: Refusal? = nil) throws {
  guard off == .size || m.count == 49 && m.first == 2 else { throw Refusal.size }
  let b = Data(m.dropFirst()); let re = Data(b[0..<32]); s.mixHash(re); s.mixKey(try dh(e, re, off: off)); s.mixKey(try dh(si, re, off: off)); _ = try s.dec(Data(b[32...])) }
/// A data message: the type, the counter and the encrypted frame.
func writeData(_ k: Data, _ n: UInt64, _ frame: Data) -> Data { Data([3]) + bigEndian(n) + encrypt(k, n, Data(), frame) }
func readData(_ k: Data, _ m: Data, off: Refusal? = nil) throws -> (n: UInt64, frame: Data) {
  guard m.count >= 25, m.first == 3 else { throw Refusal.size }
  let n = m.dropFirst().prefix(8).reduce(UInt64(0)) { $0 << 8 | UInt64($1) }
  if off != .counter && n == .max { throw Refusal.counter }
  return (n, try decrypt(k, n, Data(), Data(m.dropFirst(9)))) }
/// The receiver's memory, as a set: the highest counter of a decrypted message, and the counters of
/// decrypted messages among the 63 below it.
struct Memory {
  var highest: UInt64?, decrypted = Set<UInt64>()
  mutating func accepts(_ n: UInt64) -> Bool {
    if let highest, n <= highest, highest - n > 63 || decrypted.contains(n) { return false }
    let top = max(highest ?? n, n)
    highest = top; decrypted.insert(n); decrypted = decrypted.filter { top - $0 <= 63 }
    return true }
}
func addr(_ p: String) -> String { String(hash(Data(p.utf8)).hex.prefix(32)) }
func b64u(_ d: Data) -> String { d.base64EncodedString().replacingOccurrences(of: "+", with: "-").replacingOccurrences(of: "/", with: "_").replacingOccurrences(of: "=", with: "") }
/// A key text: the text is decoded, the key must be canonical, and encoding it again must return the same text.
func key(of text: String) throws -> Data {
  let standard = text.replacingOccurrences(of: "-", with: "+").replacingOccurrences(of: "_", with: "/")
  guard let key = Data(base64Encoded: standard + String(repeating: "=", count: (4 - standard.utf8.count % 4) % 4)) else { throw Refusal.text }
  guard canonical(key) else { throw Refusal.canonical }
  guard b64u(key) == text else { throw Refusal.text }
  return key }

let v = try JSONSerialization.jsonObject(with: Data(contentsOf: URL(fileURLWithPath: CommandLine.arguments[1]))) as! [String: Any]
let I = v["initiator"] as! [String: String], R = v["responder"] as! [String: String], K = v["keys"] as! [String: String]
var bad = 0
func check(_ n: String, _ mine: String, _ theirs: String) { let ok = mine == theirs; if !ok { bad += 1 }
  print(ok ? "ok  " : "DIFF", n); if !ok { print("  mine  ", mine); print("  theirs", theirs) } }
/// `accepted`, or the name of the check that refused the input.
func outcome(_ f: () throws -> Void) -> String { do { try f(); return "accepted" } catch { return (error as? Refusal)?.rawValue ?? "\(error)" } }
func refused(_ n: String, by: Refusal = .authentication, _ f: () throws -> Void) { check(n, outcome(f), by.rawValue) }
let si = try Priv(rawRepresentation: Data(hex: I["staticPrivate"]!)), ei = try Priv(rawRepresentation: Data(hex: I["ephemeralPrivate"]!))
let sr = try Priv(rawRepresentation: Data(hex: R["staticPrivate"]!)), er = try Priv(rawRepresentation: Data(hex: R["ephemeralPrivate"]!))
for (n, k, d) in [("I static", si, I["staticPublic"]!), ("I ephemeral", ei, I["ephemeralPublic"]!), ("R static", sr, R["staticPublic"]!), ("R ephemeral", er, R["ephemeralPublic"]!)] {
  check("public " + n, k.publicKey.rawRepresentation.hex, d) }
check("address I", addr(I["privateId"]!), I["address"]!); check("address R", addr(R["privateId"]!), R["address"]!)
check("link key I", b64u(si.publicKey.rawRepresentation), I["staticPublicInLink"]!); check("link key R", b64u(sr.publicKey.rawRepresentation), R["staticPublicInLink"]!)
// `webpoint` is the name of the Portals relay. A link to an address on it is webpoint:<address>.<public key>.
check("link", "webpoint:\(addr(R["privateId"]!)).\(b64u(sr.publicKey.rawRepresentation))", v["link"] as! String)
let pro = Data("portals-relay-e2ee/1".utf8)
check("prologue", pro.hex, v["prologue"] as! String)
let srp = sr.publicKey.rawRepresentation
var a = start(pro, srp), b = start(pro, srp)
let m1 = try writeInit(&a, si, ei, srp); check("initiation", m1.hex, v["initiation"] as! String)
let got = try readInit(&b, m1, sr); check("initiator static as read", got.rs.hex, I["staticPublic"]!)
let m2 = try writeResp(&b, er, got.re, got.rs); check("response", m2.hex, v["response"] as! String)
let initiated = a
for p in [1, 33] { refused("response byte \(p) changed") { var m = m2; m[p] ^= 1; var s = initiated; try readResp(&s, m, ei, si) } }
try readResp(&a, m2, ei, si)
check("handshake hash (I)", a.h.hex, v["handshakeHash"] as! String); check("handshake hash (R)", b.h.hex, v["handshakeHash"] as! String)
let (k1, k2) = a.split(), kb = b.split()
check("key i->r", k1.hex, K["initiatorToResponder"]!); check("key r->i", k2.hex, K["responderToInitiator"]!)
check("both sides split equal", k1.hex + k2.hex, kb.0.hex + kb.1.hex)
for (i, d) in (v["data"] as! [[String: Any]]).enumerated() {
  let n = (d["counter"] as! NSNumber).uint64Value, k = d["from"] as! String == "initiator" ? k1 : k2
  check("data \(i)", writeData(k, n, Data(hex: d["frame"] as! String)).hex, d["message"] as! String)
  let w = Data(hex: d["message"] as! String); check("data \(i) is decrypted", (try? readData(k, w))?.frame.hex ?? "refused", d["frame"] as! String)
  let o = d["from"] as! String == "initiator" ? k2 : k1
  refused("data \(i) wrong direction refused") { _ = try readData(o, w) } }
for p in [1, 33, 81] { refused("initiation byte \(p) changed") { var m = m1; m[p] ^= 1; var s = start(pro, srp); _ = try readInit(&s, m, sr) } }
refused("initiation, another prologue") { var p = pro; p[5] ^= 1; var s = start(p, srp); _ = try readInit(&s, m1, sr) }
// Key-compromise impersonation: static private of R known, sender claims to be I without I's private key
do { // attacker: has sr private and I's public only; computes ss from sr
  let ea = Priv(); var s = start(pro, srp); let ep = ea.publicKey.rawRepresentation
  s.mixHash(ep); s.mixKey(try dh(ea, srp)); let c = s.enc(si.publicKey.rawRepresentation)
  s.mixKey(try dh(sr, si.publicKey.rawRepresentation)); let m = Data([1]) + ep + c + s.enc(Data())
  var t = start(pro, srp); check("forged initiation is accepted as I", (try? readInit(&t, m, sr))?.rs.hex ?? "refused", I["staticPublic"]!)
}
refused("all-zero public key in DH", by: .zero) { _ = try dh(sr, Data(count: 32)) }

// Key texts.
/// The key 2^255 - n.
func below(_ n: Int) -> Data {
  var bytes = [Int](repeating: 0, count: 31) + [0x80]; bytes[0] -= n
  for i in 0..<31 { while bytes[i] < 0 { bytes[i] += 256; bytes[i + 1] -= 1 } }
  return Data(bytes.map { UInt8($0) }) }
/// The key n.
func small(_ n: UInt8) -> Data { Data([n]) + Data(count: 31) }
let texts = v["acceptedKeyTexts"] as! [[String: String]], refusedTexts = v["refusedKeyTexts"] as! [[String: String]]
var late = below(19); late[30] = 0xfe
let keys = [srp, below(20), below(275), late, small(0)]
check("accepted key texts", keys.map(b64u).joined(separator: " "), texts.map { $0["text"]! }.joined(separator: " "))
for (k, one) in zip(keys, texts) { check("key text: \(one["note"]!)", (try? key(of: one["text"]!))?.hex ?? "refused", one["key"]!); check("  its key", k.hex, one["key"]!) }
let lastTexts = [below(19), below(10), below(1)].map(b64u) + [b64u(srp) + "\n"]
check("refused key texts from 2^255 - 19, and one with a line end", lastTexts.joined(separator: " "), refusedTexts[5...].map { $0["text"]! }.joined(separator: " "))
// The first is refused for its top bit, the third for its 31 bytes, and the three from 2^255 - 19 for their numbers.
for (i, one) in refusedTexts.enumerated() { refused("refused key text: \(one["why"]!)", by: [0, 2, 5, 6, 7].contains(i) ? .canonical : .text) { _ = try key(of: one["text"]!) } }

// Handshake messages. Each is written from the values that the text states.
/// Compares the refused messages that this script writes with the entries of the file, and reads each entry with each check
/// switched off in turn: it is accepted only without the check that it names. The authentication cannot be switched off.
func refusals(_ what: String, _ written: [(Refusal, Data)], _ listed: [[String: String]], read: (Data, Refusal?) throws -> Void) {
  check("\(what)s", "\(written.count)", "\(listed.count)")
  for (i, ((name, message), one)) in zip(written, listed).enumerated() {
    check("\(what) \(i + 1): \(one["why"]!)", message.hex, one["message"]!); check("  its check", name.rawValue, one["check"]!)
    for off in [nil, Refusal.size, .zero, .canonical, .own] {
      check("  without \(off?.rawValue ?? "none")", outcome { try read(Data(hex: one["message"]!), off) }, off == name ? "accepted" : name.rawValue) } } }
/// The bytes, with the top bit of byte `at` set.
func topBit(_ bytes: Data, _ at: Int) -> Data { var changed = bytes; changed[at] |= 0x80; return changed }
/// The message, with the first byte of its last tag changed.
func otherTag(_ message: Data) -> Data { var changed = message; changed[message.count - 16] ^= 1; return changed }
let sip = si.publicKey.rawRepresentation, eip = ei.publicKey.rawRepresentation, zero = Data(count: 32)
let es = try dh(ei, srp), ss = try dh(si, srp)
let k9 = try Priv(rawRepresentation: Data(hex: "a023cdd083ef5bb82f10d62e59e15a6800000000000000000000000000000050"))
check("the public key 9", k9.publicKey.rawRepresentation.hex, small(9).hex)
/// `change` is applied to the first byte of the tag over the static key, before the encrypted key is hashed.
func craft(e: Data = eip, es: Data = es, written: Data = sip, ss: Data = ss, payload: Data = Data(), change: UInt8 = 0) -> Data {
  var s = start(pro, srp); s.mixHash(e); s.mixKey(es); var c = Data(encrypt(s.k, 0, s.h, written)); c[32] ^= change
  s.mixHash(c); s.mixKey(ss); return Data([1]) + e + c + s.enc(payload) }
let order8 = Data(hex: "e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800")
refusals("refused initiation", [
  (.zero, craft(e: zero, es: zero)),
  (.zero, craft(e: small(1), es: zero)),
  (.zero, craft(e: order8, es: zero)),
  (.canonical, craft(written: topBit(sip, 31))),
  (.canonical, craft(written: below(10), ss: try dh(k9, srp))),
  (.own, craft(written: srp, ss: try dh(sr, srp))),
  (.zero, craft(written: order8, ss: zero)),
  (.authentication, topBit(m1, 32)),
  (.size, craft(payload: Data(count: 1))),
  (.authentication, otherTag(m1)),
  (.authentication, craft(change: 1)),
], (v["refusedInitiations"] as! [[String: String]]).filter { $0["check"] != nil }) { var s = start(pro, srp); _ = try readInit(&s, $0, sr, off: $1) }
for one in v["refusedInitiations"] as! [[String: String]] where one["check"] == nil {
  refused("refused with every check: \(one["why"]!)", by: .zero) { var s = start(pro, srp); _ = try readInit(&s, Data(hex: one["message"]!), sr) }
  refused("  and without the check zero") { var s = start(pro, srp); _ = try readInit(&s, Data(hex: one["message"]!), sr, off: .zero) } }
let accepted = v["acceptedInitiations"] as! [[String: String]]
let written = [craft(written: small(9), ss: try dh(k9, srp)), craft(e: topBit(eip, 31)), craft(e: below(10), es: try dh(k9, srp))]
check("accepted initiations", written.map(\.hex).joined(separator: " "), accepted.map { $0["message"]! }.joined(separator: " "))
for one in accepted { var s = start(pro, srp)
  check("accepted initiation: \(one["note"]!)", (try? readInit(&s, Data(hex: one["message"]!), sr))?.rs.hex ?? "refused", one["initiatorStatic"]!) }

// Responses to the main initiation.
let erp = er.publicKey.rawRepresentation, ee = try dh(er, eip), se = try dh(er, sip)
func craftResp(e: Data = erp, ee: Data = ee, se: Data = se, payload: Data = Data()) -> Data {
  var s = initiated; s.mixHash(e); s.mixKey(ee); s.mixKey(se); return Data([2]) + e + s.enc(payload) }
func readResponse(_ message: Data, off: Refusal?) throws { var s = initiated; try readResp(&s, message, ei, si, off: off) }
refusals("refused response", [
  (.zero, craftResp(e: zero, ee: zero, se: zero)),
  (.zero, craftResp(e: small(1), ee: zero, se: zero)),
  (.zero, craftResp(e: order8, ee: zero, se: zero)),
  (.authentication, topBit(m2, 32)),
  (.size, craftResp(payload: Data(count: 1))),
  (.authentication, otherTag(m2)),
], v["refusedResponses"] as! [[String: String]], read: readResponse)
let acceptedResp = v["acceptedResponses"] as! [[String: String]]
let writtenResp = [craftResp(e: topBit(erp, 31)), craftResp(e: below(10), ee: try dh(k9, eip), se: try dh(k9, sip))]
check("accepted responses", writtenResp.map(\.hex).joined(separator: " "), acceptedResp.map { $0["message"]! }.joined(separator: " "))
for one in acceptedResp { check("accepted response: \(one["note"]!)", outcome { try readResponse(Data(hex: one["message"]!), off: nil) }, "accepted") }

// Data messages that are refused. An entry that names no check is refused before it is decrypted.
let refusedData = v["refusedData"] as! [[String: String]]
let first = writeData(k1, 0, Data(hex: "a16474797065656e746572")), last = writeData(k2, .max, Data("portals".utf8))
check("refused data messages", [last, first.prefix(24), otherTag(first)].map(\.hex).joined(separator: " "), refusedData.map { $0["message"]! }.joined(separator: " "))
check("the counter 2^64 - 1 is accepted without its check", (try? readData(k2, last, off: .counter))?.frame.hex ?? "refused", Data("portals".utf8).hex)
for one in refusedData {
  let message = Data(hex: one["message"]!), key = one["from"]! == "initiator" ? k1 : k2
  check("refused data message: \(one["why"]!)", outcome { _ = try readData(key, message) }, one["check"] ?? (message == last ? "counter" : "size")) }

// The receiver's memory.
let memory = v["memory"] as! [String: Any], km = Data(hex: memory["key"] as! String), frame = Data(hex: memory["frame"] as! String)
for (i, sequence) in (memory["sequences"] as! [[String: Any]]).enumerated() {
  var held = Memory()
  for (j, step) in (sequence["steps"] as! [[String: Any]]).enumerated() {
    let n = (step["counter"] as! NSNumber).uint64Value, result = step["result"] as! String
    var m = writeData(km, n, frame); if result == "not opened" { m[m.count - 1] ^= 1 }
    check("memory \(i + 1), step \(j + 1), counter \(n)", m.hex, step["message"] as! String)
    var mine = "not opened"
    if let decrypted = try? readData(km, Data(hex: step["message"] as! String)) { mine = held.accepts(decrypted.n) ? "accepted" : "dropped" }
    check("  \(result)", mine, result) } }

print(bad == 0 ? "ALL MATCH" : "\(bad) differ")
exit(bad == 0 ? 0 : 1)
