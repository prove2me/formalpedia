-- Prove2me | Theorems.hex_6c.hex_3d.Thm_JwsEmsaPss_pss_sign_verify_jws
-- name    : JwsEmsaPss.pss_sign_verify_jws
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:35:16.832973+00:00
-- url     : https://prove2.me/theorems/6c3d382e-042d-5a58-b0d3-980b1abc65ba
-- title:
--   RSASSA-PSS correctness at the JWS PS* parameters
-- statement:
--   **RSASSA-PSS correctness at the JWS parameters.** The same statement as the general RSASSA-PSS correctness theorem, specialised to RFC 7518 section 3.5: salt length equal to the digest length $h\in\{32,48,64\}$, MGF1 over the same hash (defined, not abstract), and a modulus of at least 2048 bits. Signing succeeds with a signature of $\lceil\mathrm{modBits}/8\rceil$ octets and verification accepts it. Limits: correctness only; nothing about security, salt generation, key generation, or deployed software.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.1, sections 8.1, 9.1.1, 9.1.2, B.2.1; RFC 7518 section 3.5

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss

/-- JWS PS256/PS384/PS512 (RFC 7518 §3.5) with an RSA key of at least 2048 bits: `sLen = hLen`,
MGF1 with the same hash; RSASSA-PSS-SIGN succeeds and RSASSA-PSS-VERIFY accepts its output. -/
theorem pss_sign_verify_jws (Hash : Octets → Octets) (hLen inputLimit : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hh : hLen = 32 ∨ hLen = 48 ∨ hLen = 64)
    (p q e d modBits : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (hd : 0 < d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)])
    (hlo : 2 ^ (modBits - 1) ≤ p * q) (hhi : p * q < 2 ^ modBits)
    (hmod : 2048 ≤ modBits)
    (hbig : emLen (modBits - 1) - hLen - 1 ≤ 2 ^ 32 * hLen)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = hLen) :
    ∃ S, pssSign Hash (mgf1Total Hash hLen) hLen hLen inputLimit (p * q) d modBits M salt
        = some S ∧
      S.length = modOctets modBits ∧
      pssVerify Hash (mgf1Total Hash hLen) hLen hLen inputLimit (p * q) e modBits M S
        = true := by sorry

end JwsEmsaPss
