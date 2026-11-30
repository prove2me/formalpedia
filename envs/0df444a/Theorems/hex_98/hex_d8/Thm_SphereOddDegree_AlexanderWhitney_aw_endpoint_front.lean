-- Prove2me | Theorems.hex_98.hex_d8.Thm_SphereOddDegree_AlexanderWhitney_aw_endpoint_front
-- name    : SphereOddDegree.AlexanderWhitney.aw_endpoint_front
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:51:32.202947+00:00
-- url     : https://prove2.me/theorems/98d83e36-87e9-5e2c-be10-bf55661eed39
-- title:
--   Alexander Whitney: aw endpoint front
-- statement:
--   **Front endpoint.** Deleting the *top* vertex of the front `(p+1)`-face
--   recovers the front `p`-face: `δ (last) ≫ frontFace (p+1) q ≫ cast = frontFace p
--   (q+1)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L198-L208
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L198-L208

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.aw_endpoint_front (p q : ℕ) :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ frontFace (p + 1) q ≫ awCastLeft p q
      = frontFace p (q + 1) := by sorry
