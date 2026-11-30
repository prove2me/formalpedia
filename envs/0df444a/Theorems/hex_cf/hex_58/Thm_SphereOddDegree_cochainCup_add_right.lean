-- Prove2me | Theorems.hex_cf.hex_58.Thm_SphereOddDegree_cochainCup_add_right
-- name    : SphereOddDegree.cochainCup_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:56.388703+00:00
-- url     : https://prove2.me/theorems/cf581c2d-3e5a-4154-8848-2977d6c4f7db
-- title:
--   Sphere Odd Degree: cochain Cup add right
-- statement:
--   The cup product is additive in its right argument.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L147-L152
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L147-L152

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_add_right {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) (ψ ψ' : singularCochainGroup R Z q) :
    cochainCup p q φ (ψ + ψ') = cochainCup p q φ ψ + cochainCup p q φ ψ' := by sorry
