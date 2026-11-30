-- Prove2me | Theorems.hex_ab.hex_cd.Thm_SphereOddDegree_AlexanderWhitney_backFace_zero
-- name    : SphereOddDegree.AlexanderWhitney.backFace_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:14:53.273965+00:00
-- url     : https://prove2.me/theorems/abcdd1e7-c467-5baa-b2f0-bcd127250de7
-- title:
--   Alexander Whitney: back Face zero
-- statement:
--   The first vertex of the back `q`-face is `p`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L102-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L102-L103

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.backFace_zero (p q : ℕ) : ((backFace p q).toOrderHom 0 : ℕ) = p := by sorry
