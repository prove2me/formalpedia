-- Prove2me | Theorems.hex_51.hex_92.Thm_SphereOddDegree_AlexanderWhitney_backSimplex_faceSimplex_of_gt
-- name    : SphereOddDegree.AlexanderWhitney.backSimplex_faceSimplex_of_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:57:29.103732+00:00
-- url     : https://prove2.me/theorems/5192f50e-a588-5f32-bb9d-daf9e1d4c507
-- title:
--   Alexander Whitney: back Simplex face Simplex of gt
-- statement:
--   **Simplex-level internal back face, `p < k`.** The back `q`-face of the `k`-th
--   boundary face of `σ` (for `k > p`) equals the `(k-p)`-th boundary face of the
--   back `(q+1)`-face of `σ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L265-L273
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L265-L273

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.backSimplex_faceSimplex_of_gt (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : p < k.val)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    backSimplex X p q (faceSimplex X (p + q) k σ)
      = faceSimplex X q (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2))
          (backSimplex X p (q + 1) σ) := by sorry
