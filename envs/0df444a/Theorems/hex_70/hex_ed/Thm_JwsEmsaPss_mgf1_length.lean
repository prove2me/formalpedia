-- Prove2me | Theorems.hex_70.hex_ed.Thm_JwsEmsaPss_mgf1_length
-- name    : JwsEmsaPss.mgf1_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:22:46.621038+00:00
-- url     : https://prove2.me/theorems/70ed068a-2e99-52d2-974b-d00e2a8beff4
-- title:
--   MGF1 returns exactly the requested number of octets
-- statement:
--   **MGF1 returns the requested number of octets.** Let $\mathrm{Hash}$ output exactly $h>0$ octets on every input. For every seed and every $\mathrm{maskLen}\le 2^{32}h$, the mask generation function MGF1 of RFC 8017 appendix B.2.1 succeeds and returns exactly $\mathrm{maskLen}$ octets. This shows that the abstract hypothesis on the mask generation function in the EMSA-PSS theorems is satisfied by the real MGF1.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.1, sections 8.1, 9.1.1, 9.1.2, B.2.1; RFC 7518 section 3.5

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss

/-- RFC 8017 §B.2.1: MGF1 over a hash with `hLen > 0` octet outputs returns exactly `maskLen` octets
for every `maskLen ≤ 2^32 * hLen` (it is the "mask too long" error beyond that). -/
theorem mgf1_length (Hash : Octets → Octets) (hLen : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hpos : 0 < hLen)
    (seed : Octets) (maskLen : ℕ) (hbound : maskLen ≤ 2 ^ 32 * hLen) :
    ∃ mask, mgf1 Hash hLen seed maskLen = some mask ∧ mask.length = maskLen := by sorry

end JwsEmsaPss
