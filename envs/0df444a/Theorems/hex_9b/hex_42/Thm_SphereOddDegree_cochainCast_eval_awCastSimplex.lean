-- Prove2me | Theorems.hex_9b.hex_42.Thm_SphereOddDegree_cochainCast_eval_awCastSimplex
-- name    : SphereOddDegree.cochainCast_eval_awCastSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:58.539002+00:00
-- url     : https://prove2.me/theorems/9b42c782-b86d-41e8-ad8f-0e2aa7db879a
-- title:
--   Sphere Odd Degree: cochain Cast eval aw Cast Simplex
-- statement:
--   **Evaluation of the degree-cast cochain.** Evaluating `cochainCast` of the
--   `δφ ⌣ ψ` term on `σ` equals evaluating the original cochain on the cast simplex
--   `awCastSimplex X p q σ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L152-L166
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L152-L166

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCast_eval_awCastSimplex (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ)
    (χ : singularCochainGroup R X (p + 1 + q)) (σ : singularSimplices X (p + q + 1)) :
    cochainEval (p + q + 1) (cochainCast (aw_degree_left_succ p q) χ) σ
      = cochainEval (p + 1 + q) χ (awCastSimplex X p q σ) := by sorry
