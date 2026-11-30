-- Prove2me | Theorems.hex_8e.hex_be.Thm_SphereOddDegree_AlexanderWhitney_frontFace_zero
-- name    : SphereOddDegree.AlexanderWhitney.frontFace_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:26.043269+00:00
-- url     : https://prove2.me/theorems/8ebebee0-751f-4145-bd59-3dca0279a0d4
-- title:
--   Alexander Whitney: front Face zero
-- statement:
--   The first vertex of the front `p`-face is `0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L99-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L99-L99

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontFace_zero (p q : ℕ) : ((frontFace p q).toOrderHom 0 : ℕ) = 0 := by sorry
