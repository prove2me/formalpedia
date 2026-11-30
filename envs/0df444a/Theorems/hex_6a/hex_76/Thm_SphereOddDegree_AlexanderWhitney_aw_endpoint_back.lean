-- Prove2me | Theorems.hex_6a.hex_76.Thm_SphereOddDegree_AlexanderWhitney_aw_endpoint_back
-- name    : SphereOddDegree.AlexanderWhitney.aw_endpoint_back
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:02.53355+00:00
-- url     : https://prove2.me/theorems/6a76d27a-1107-5776-a631-aee86b545186
-- title:
--   Alexander Whitney: aw endpoint back
-- statement:
--   **Back endpoint.** Deleting the *bottom* vertex of the back `(q+1)`-face
--   recovers the back `q`-face (block shifted by one): `δ 0 ≫ backFace p (q+1) =
--   backFace (p+1) q ≫ cast`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L213-L222
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L213-L222

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.aw_endpoint_back (p q : ℕ) :
    SimplexCategory.δ 0 ≫ backFace p (q + 1)
      = backFace (p + 1) q ≫ awCastLeft p q := by sorry
