-- Prove2me | Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
-- name    : SphereOddDegree.cochainCup_zero_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:33:37.250057+00:00
-- url     : https://prove2.me/theorems/7181adf5-60d1-57ce-9fe6-654e90aa7922
-- title:
--   Sphere Odd Degree: cochain Cup zero right
-- statement:
--   The Sphere Odd Degree construction uses the cochain Cup zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L176-L180
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L176-L180

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_zero_right {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) :
    cochainCup p q φ (0 : singularCochainGroup R Z q) = 0 := by sorry
