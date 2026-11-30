-- Prove2me | Theorems.hex_58.hex_d2.Thm_SphereOddDegree_AlexanderWhitney_frontSimplex_faceSimplex_of_gt
-- name    : SphereOddDegree.AlexanderWhitney.frontSimplex_faceSimplex_of_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:51.707501+00:00
-- url     : https://prove2.me/theorems/58d250e3-9185-5566-b4b5-6a52b96ecb79
-- title:
--   Alexander Whitney: front Simplex face Simplex of gt
-- statement:
--   **Simplex-level internal front face, `p < k`.** The front `p`-face of the
--   `k`-th boundary face of `σ` (for `k > p`) equals the front `p`-face of `σ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L255-L260
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L255-L260

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontSimplex_faceSimplex_of_gt (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : p < k.val)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    frontSimplex X p q (faceSimplex X (p + q) k σ) = frontSimplex X p (q + 1) σ := by sorry
