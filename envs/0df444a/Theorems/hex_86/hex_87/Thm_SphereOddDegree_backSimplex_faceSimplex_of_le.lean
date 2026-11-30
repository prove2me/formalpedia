-- Prove2me | Theorems.hex_86.hex_87.Thm_SphereOddDegree_backSimplex_faceSimplex_of_le
-- name    : SphereOddDegree.backSimplex_faceSimplex_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:28.565937+00:00
-- url     : https://prove2.me/theorems/8687f416-fda7-54bd-8578-cba899e7d622
-- title:
--   Sphere Odd Degree: back Simplex face Simplex of le
-- statement:
--   **Simplex-level internal back face, `k ≤ p`.** Independent of `k`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L194-L201
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L194-L201

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.backSimplex_faceSimplex_of_le (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : k.val ≤ p)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    backSimplex X p q (faceSimplex X (p + q) k σ)
      = backSimplex X (p + 1) q (awCastSimplex X p q σ) := by sorry
