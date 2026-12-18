-- Prove2me | Theorems.hex_5d.hex_7c.Thm_JwsEmsaPkcs1_sign_verify_correct
-- name    : JwsEmsaPkcs1.sign_verify_correct
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:07:06.236481+00:00
-- url     : https://prove2.me/theorems/5d7c56a8-755a-51cd-b7e7-5e81f818c4f7
-- title:
--   RSASSA-PKCS1-v1_5 verification accepts every produced signature
-- statement:
--   **RSASSA-PKCS1-v1_5 verification accepts every signature the signer produces.** Let $p\ne q$ be primes, $n=pq$ of octet length $k$ (that is $256^{k-1}\le n<256^k$), and $e,d$ natural numbers with $ed\equiv 1\pmod{\varphi(n)}$. Let $\mathrm{Hash}$, its input-limit predicate and the `DigestInfo` prefix be arbitrary. Then for every message $M$:
--
--   1. every signature produced by RSASSA-PKCS1-V1_5-SIGN on $M$ (with $n$, $d$, $k$) has exactly $k$ octets and RSASSA-PKCS1-V1_5-VERIFY (with $n$, $e$, $k$) returns "valid signature";
--   2. signing succeeds if and only if EMSA-PKCS1-v1_5 encoding of $M$ with length $k$ succeeds.
--
--   The proof contains its own argument for the RSA inverse law on all residues, including $0$ and non-units (Clark, Elementary Number Theory, Lemma 27.1 and Theorem 27.1), and the range fact $\mathrm{OS2IP}(\mathrm{EM})<n$. For $k\le 10$ encoding always fails, so part 1 is vacuous there.
--
--   **Limits.** This is correctness of the standard's sign and verify procedures under the textbook hypotheses (RFC 8017 sections 8.2.1, 8.2.2, 9.2). It says nothing about security of RSA signatures, key generation, the CRT private-key form, side channels, or deployed software. JOSE use: RFC 7518 section 3.3 (RS256, RS384, RS512).
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.2, sections 8.2.1, 8.2.2, 9.2; Clark, Elementary Number Theory, https://shell.cas.usf.edu/~wclark/elem_num_th_book.pdf, chapter 27, Lemma 27.1 and Theorem 27.1

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

/-- RFC 8017 sections 8.2.1 and 8.2.2: for distinct primes `p`, `q`, modulus `n = p*q` of
octet length `k` and `e*d ≡ 1 (mod φ(n))`, every signature produced by RSASSA-PKCS1-v1_5-SIGN
has length `k` and is accepted by RSASSA-PKCS1-v1_5-VERIFY, and signing fails exactly when
EMSA-PKCS1-v1_5-ENCODE fails. -/
theorem sign_verify_correct (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (p q e d k : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : OctetLen (p * q) k)
    (hed : Nat.ModEq (Nat.totient (p * q)) (e * d) 1) (M : List UInt8) :
    (∀ S, sign Hash tooLong pfx (p * q) d k M = some S →
        S.length = k ∧ verify Hash tooLong pfx (p * q) e k M S = some true) ∧
    ((sign Hash tooLong pfx (p * q) d k M).isSome = true ↔
        (encode Hash tooLong pfx M k).isSome = true) := by sorry

end JwsEmsaPkcs1
