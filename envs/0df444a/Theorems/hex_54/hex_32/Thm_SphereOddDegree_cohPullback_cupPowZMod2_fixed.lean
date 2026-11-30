-- Prove2me | Theorems.hex_54.hex_32.Thm_SphereOddDegree_cohPullback_cupPowZMod2_fixed
-- name    : SphereOddDegree.cohPullback_cupPowZMod2_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:49:33.233466+00:00
-- url     : https://prove2.me/theorems/54327d52-8c1c-57ee-90d7-b5d7ff732f59
-- title:
--   Sphere Odd Degree: coh Pullback cup Pow ZMod2 fixed
-- statement:
--   **Fixed-point cup powers.** If `f^* a = a` (a degree-one class fixed by the
--   pullback of a self-map), then `f^*(a^n) = a^n` for all `n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L631-L634
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L631-L634

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cohPullback_cupPowZMod2_fixed {X : TopCat.{0}} (f : X ⟶ X) (a : cohomologyZMod2 X 1)
    (ha : (cohPullback f 1).hom a = a) (n : ℕ) :
    (cohPullback f n).hom (cupPowZMod2 a n) = cupPowZMod2 a n := by sorry
