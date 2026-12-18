-- Prove2me | Theorems.hex_86.hex_21.Thm_JwsEmsaPss_pss_sign_verify
-- name    : JwsEmsaPss.pss_sign_verify
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:33:24.973369+00:00
-- url     : https://prove2.me/theorems/8621d95e-a3b1-55d0-9eb7-fdf10bf6b045
-- title:
--   RSASSA-PSS verification accepts every produced signature
-- statement:
--   **RSASSA-PSS verification accepts every signature the signer produces.** Let $p\ne q$ be primes, $n=pq$ with exactly $\mathrm{modBits}$ bits, $e,d>0$ with $ed\equiv 1\pmod{(p-1)(q-1)}$, a hash with $h$-octet outputs, an MGF returning the requested number of octets at the length used, $\mathrm{emLen}=\lceil(\mathrm{modBits}-1)/8\rceil\ge h+s+2$, a message within the hash limit and a salt of $s$ octets. Then RSASSA-PSS-SIGN (RFC 8017 section 8.1.1) succeeds with a signature of exactly $\lceil\mathrm{modBits}/8\rceil$ octets and RSASSA-PSS-VERIFY (section 8.1.2) accepts it. The proof includes its own argument for the RSA inverse law on all residues including $0$ and non-units. Limits: correctness only, with a given (not random) salt; nothing about security, key generation or implementations.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.1, sections 8.1, 9.1.1, 9.1.2, B.2.1; RFC 7518 section 3.5

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss

/-- RFC 8017 §8.1: with `n = p q` for distinct primes, `e d ≡ 1 (mod (p-1)(q-1))`, `n` of exactly
`modBits` bits, RSASSA-PSS-SIGN succeeds and RSASSA-PSS-VERIFY accepts its output. -/
theorem pss_sign_verify (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets)
    (hLen sLen inputLimit : ℕ) (hHash : ∀ x, (Hash x).length = hLen)
    (p q e d modBits : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (hd : 0 < d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)])
    (hlo : 2 ^ (modBits - 1) ≤ p * q) (hhi : p * q < 2 ^ modBits)
    (hMGF : ∀ s, (MGF s (emLen (modBits - 1) - hLen - 1)).length
      = emLen (modBits - 1) - hLen - 1)
    (hlen : hLen + sLen + 2 ≤ emLen (modBits - 1))
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = sLen) :
    ∃ S, pssSign Hash MGF hLen sLen inputLimit (p * q) d modBits M salt = some S ∧
      S.length = modOctets modBits ∧
      pssVerify Hash MGF hLen sLen inputLimit (p * q) e modBits M S = true := by sorry

end JwsEmsaPss
