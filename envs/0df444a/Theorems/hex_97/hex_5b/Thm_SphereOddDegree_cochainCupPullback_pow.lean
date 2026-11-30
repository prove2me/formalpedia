-- Prove2me | Theorems.hex_97.hex_5b.Thm_SphereOddDegree_cochainCupPullback_pow
-- name    : SphereOddDegree.cochainCupPullback_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:41.087319+00:00
-- url     : https://prove2.me/theorems/975b4f64-db38-591a-99b6-2aa3bfd0b777
-- title:
--   Sphere Odd Degree: cochain Cup Pullback pow
-- statement:
--   The abstract `pow` of `cochainCupPullback` is the cochain power `cochainPow`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L120-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L120-L125

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.cochainCupPullback_pow {R : Type} [CommRing R] {X : TopCat.{0}} (f : X ⟶ X)
    (φ : singularCochainGroup R X 1) (n : ℕ) :
    (cochainCupPullback f).pow φ n = cochainPow φ n := by sorry
