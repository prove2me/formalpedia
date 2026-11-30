-- Prove2me | Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
-- name    : SphereOddDegree.cochainOne_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:45:04.595218+00:00
-- url     : https://prove2.me/theorems/5b39ec3b-ab21-4b29-856a-4e31ec32c21d
-- title:
--   Sphere Odd Degree: cochain One eval
-- statement:
--   The Sphere Odd Degree construction uses the cochain One eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L232-L238
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L232-L238

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainOne_eval {R : Type} [CommRing R] {Z : TopCat.{0}}
    (τ : singularSimplices Z 0) : cochainEval 0 (cochainOne (R := R) (Z := Z)) τ = 1 := by sorry
