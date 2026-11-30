-- Prove2me | Theorems.hex_a7.hex_6e.Thm_SphereOddDegree_cochainPow_fixedZMod2
-- name    : SphereOddDegree.cochainPow_fixedZMod2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:53.956899+00:00
-- url     : https://prove2.me/theorems/a76edbe3-37eb-41a1-a0b5-6c5848040614
-- title:
--   Sphere Odd Degree: cochain Pow fixed ZMod2
-- statement:
--   `ZMod 2` specialization of the cochain-level fixed-point power theorem:
--   `f^*φ = φ ⟹ f^*(φⁿ) = φⁿ` over `ZMod 2`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L138-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L138-L141

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.cochainPow_fixedZMod2 {X : TopCat.{0}} (f : X ⟶ X)
    (φ : singularCochainGroup (ZMod 2) X 1) (hφ : cochainPullback f 1 φ = φ) (n : ℕ) :
    cochainPullback f n (cochainPowZMod2 φ n) = cochainPowZMod2 φ n := by sorry
