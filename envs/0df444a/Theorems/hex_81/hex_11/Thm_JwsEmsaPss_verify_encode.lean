-- Prove2me | Theorems.hex_81.hex_11.Thm_JwsEmsaPss_verify_encode
-- name    : JwsEmsaPss.verify_encode
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:25:35.170361+00:00
-- url     : https://prove2.me/theorems/8111249d-fdd2-52d5-a3d9-9ffa417a2adf
-- title:
--   EMSA-PSS-VERIFY accepts every output of EMSA-PSS-ENCODE
-- statement:
--   **EMSA-PSS-VERIFY accepts every output of EMSA-PSS-ENCODE.** Let $\mathrm{Hash}$ be any function with $h$-octet outputs and $\mathrm{MGF}$ any mask generation function that returns exactly the requested number of octets at the length $\mathrm{emLen}-h-1$ used. Let $\mathrm{emBits}$ be such that $\mathrm{emLen}=\lceil \mathrm{emBits}/8\rceil\ge h+s+2$, and let $M$ pass the hash input limit and $\mathrm{salt}$ have exactly $s$ octets. Then encoding succeeds with an $\mathrm{EM}$ of exactly $\mathrm{emLen}$ octets whose $8\,\mathrm{emLen}-\mathrm{emBits}$ leftmost bits are zero, and EMSA-PSS-VERIFY on $(M,\mathrm{EM},\mathrm{emBits})$ answers "consistent". The hypothesis $\mathrm{emLen}\ge h+s+2$ is implied by the RFC's $\mathrm{emBits}\ge 8h+8s+9$. Source: RFC 8017 sections 9.1.1 and 9.1.2. Limits: the salt is an input rather than random, and nothing is said about security.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.1, sections 8.1, 9.1.1, 9.1.2, B.2.1; RFC 7518 section 3.5

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss

/-- RFC 8017 §9.1: for any hash `Hash` with `hLen`-octet outputs and any mask generation function `MGF`
returning the requested number of octets (at the one length used), whenever `emLen ≥ hLen + sLen + 2`
and the message passes the hash input limit, EMSA-PSS-ENCODE with a salt of `sLen` octets succeeds
and EMSA-PSS-VERIFY outputs "consistent" on its result. -/
theorem verify_encode (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets)
    (hLen sLen inputLimit : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen)
    (emBits : ℕ)
    (hMGF : ∀ s, (MGF s (emLen emBits - hLen - 1)).length = emLen emBits - hLen - 1)
    (hlen : hLen + sLen + 2 ≤ emLen emBits)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = sLen) :
    ∃ em, encode Hash MGF hLen sLen inputLimit M salt emBits = .ok em ∧
      em.length = emLen emBits ∧
      headLeftBitsZero (zeroBits emBits) em = true ∧
      verify Hash MGF hLen sLen inputLimit M em emBits = true := by sorry

end JwsEmsaPss
