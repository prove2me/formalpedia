-- Prove2me | Theorems.hex_d3.hex_70.Thm_JwsEd448Enc_parameters
-- name    : JwsEd448Enc.parameters
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:38:20.601218+00:00
-- url     : https://prove2.me/theorems/d3702bd1-b037-55ed-a654-b12d2ce7cab6
-- title:
--   Ed448 parameter sizes
-- statement:
--   With $p=2^{448}-2^{224}-1$ and $L=2^{446}-13818066809895115352007386748515426880336692474882178609894547503885$ (RFC 8032 Table 2): $2^{445}<L<2^{446}$, $2^{447}<p<2^{448}$ and $p$ is odd.
-- source:
--   RFC 8032 Table 2 (section 5.2)

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- Size facts about the Ed448 prime p and the group order L. -/
theorem parameters :
    2 ^ 445 < L ∧ L < 2 ^ 446 ∧ 2 ^ 447 < p ∧ p < 2 ^ 448 ∧ p % 2 = 1 := by sorry

end JwsEd448Enc
