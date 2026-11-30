-- Prove2me | Theorems.hex_79.hex_89.Thm_SphereOddDegree_cochainCupZMod2_naturality
-- name    : SphereOddDegree.cochainCupZMod2_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:24.457923+00:00
-- url     : https://prove2.me/theorems/7989c443-b9ce-4ddb-bae2-9e2f5cbfc747
-- title:
--   Sphere Odd Degree: cochain Cup ZMod2 naturality
-- statement:
--   Naturality of the `ZMod 2` cochain cup product.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L313-L317
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L313-L317

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCupZMod2_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y p) (ψ : singularCochainGroup (ZMod 2) Y q) :
    cochainPullback f (p + q) (cochainCupZMod2 p q φ ψ)
      = cochainCupZMod2 p q (cochainPullback f p φ) (cochainPullback f q ψ) := by sorry
