-- Prove2me | Theorems.hex_d4.hex_d6.Thm_SphereOddDegree_frontSimplex_faceSimplex_of_le
-- name    : SphereOddDegree.frontSimplex_faceSimplex_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:20.545701+00:00
-- url     : https://prove2.me/theorems/d4d65eb5-6599-5e13-89eb-e40805046089
-- title:
--   Sphere Odd Degree: front Simplex face Simplex of le
-- statement:
--   **Simplex-level internal front face, `k ≤ p`.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L184-L191
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L184-L191

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.frontSimplex_faceSimplex_of_le (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : k.val ≤ p)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    frontSimplex X p q (faceSimplex X (p + q) k σ)
      = faceSimplex X p ⟨k.val, by omega⟩ (frontSimplex X (p + 1) q (awCastSimplex X p q σ)) := by sorry
