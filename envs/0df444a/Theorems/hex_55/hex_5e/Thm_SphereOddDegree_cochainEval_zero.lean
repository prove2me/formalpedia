-- Prove2me | Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
-- name    : SphereOddDegree.cochainEval_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:33:35.109116+00:00
-- url     : https://prove2.me/theorems/555ef179-5c99-478a-92b2-3413163928ad
-- title:
--   Sphere Odd Degree: cochain Eval zero
-- statement:
--   The Sphere Odd Degree construction uses the cochain Eval zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L103-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L103-L105

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainEval_zero {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (τ : singularSimplices Z p) :
    cochainEval p (0 : singularCochainGroup R Z p) τ = 0 := by sorry

attribute [defeq] SphereOddDegree.cochainEval_zero
