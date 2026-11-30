-- Prove2me | Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
-- name    : SphereOddDegree.cochainCup_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:26:23.838278+00:00
-- url     : https://prove2.me/theorems/a95f572b-cec5-479c-b866-a9be72839de1
-- title:
--   Sphere Odd Degree: cochain Cup eval
-- statement:
--   **Defining formula of the cup product.** The value of `φ ⌣ ψ` on a singular
--   `(p+q)`-simplex `σ` is `φ(front_p σ) · ψ(back_q σ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L121-L134
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L121-L134

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_eval {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q)
    (σ : singularSimplices Z (p + q)) :
    cochainEval (p + q) (cochainCup p q φ ψ) σ
      = cochainEval p φ (frontSimplex Z p q σ) * cochainEval q ψ (backSimplex Z p q σ) := by sorry
