-- Prove2me | Theorems.hex_c6.hex_43.Thm_SphereOddDegree_SphereOrientationPos_degree_comp
-- name    : SphereOddDegree.SphereOrientationPos.degree_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:00.644482+00:00
-- url     : https://prove2.me/theorems/c643ced5-2f5a-484c-8dca-2b2fef3f07fb
-- title:
--   Sphere Orientation Pos: degree comp
-- statement:
--   The degree is multiplicative: `degree (g ∘ f) = degree g * degree f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L91-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L91-L93

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_bb.hex_03.Thm_SphereOddDegree_SphereOrientation_degree_comp

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)

theorem SphereOddDegree.SphereOrientationPos.degree_comp {n : ℕ} (hn : 1 ≤ n) (f g : C(Sphere n, Sphere n)) :
    o.degree hn (g.comp f) = o.degree hn g * o.degree hn f := by sorry
