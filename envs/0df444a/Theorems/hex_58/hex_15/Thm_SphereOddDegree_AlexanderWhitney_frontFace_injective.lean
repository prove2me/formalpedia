-- Prove2me | Theorems.hex_58.hex_15.Thm_SphereOddDegree_AlexanderWhitney_frontFace_injective
-- name    : SphereOddDegree.AlexanderWhitney.frontFace_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:05.403885+00:00
-- url     : https://prove2.me/theorems/5815df17-1635-5aef-b4d9-e180b19e83a3
-- title:
--   Alexander Whitney: front Face injective
-- statement:
--   The front face map is injective on vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L118-L124
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L118-L124

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontFace_injective (p q : ℕ) :
    Function.Injective (frontFace p q).toOrderHom := by sorry
