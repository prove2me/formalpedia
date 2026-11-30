-- Prove2me | Theorems.hex_80.hex_34.Thm_SphereOddDegree_cochainCast_eval_right
-- name    : SphereOddDegree.cochainCast_eval_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:20.852183+00:00
-- url     : https://prove2.me/theorems/80342fc6-905e-557f-a89b-d0d43f02c034
-- title:
--   Sphere Odd Degree: cochain Cast eval right
-- statement:
--   **Evaluation of the right (definitional) degree cast.** Since `p+(q+1)` is
--   definitionally `(p+q)+1`, the `φ ⌣ δψ` cast is the identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L170-L174
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L170-L174

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCast_eval_right (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ)
    (χ : singularCochainGroup R X (p + (q + 1))) (σ : singularSimplices X (p + q + 1)) :
    cochainEval (p + q + 1) (cochainCast (aw_degree_right_succ p q) χ) σ
      = cochainEval (p + (q + 1)) χ σ := by sorry
