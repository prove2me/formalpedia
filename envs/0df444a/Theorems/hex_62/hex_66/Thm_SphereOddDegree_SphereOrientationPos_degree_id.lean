-- Prove2me | Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
-- name    : SphereOddDegree.SphereOrientationPos.degree_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:26:16.455742+00:00
-- url     : https://prove2.me/theorems/62665ef0-d873-4471-bb15-44d28dc5b77c
-- title:
--   Sphere Orientation Pos: degree id
-- statement:
--   The degree of the identity map is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L86-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L86-L88

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)

theorem SphereOddDegree.SphereOrientationPos.degree_id {n : ℕ} (hn : 1 ≤ n) :
    o.degree hn (ContinuousMap.id (Sphere n)) = 1 := by sorry
