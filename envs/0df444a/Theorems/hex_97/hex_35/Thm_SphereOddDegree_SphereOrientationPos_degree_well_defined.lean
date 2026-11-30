-- Prove2me | Theorems.hex_97.hex_35.Thm_SphereOddDegree_SphereOrientationPos_degree_well_defined
-- name    : SphereOddDegree.SphereOrientationPos.degree_well_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:57:13.191945+00:00
-- url     : https://prove2.me/theorems/9735f31e-6ead-518b-b9f5-032ed71ba448
-- title:
--   Sphere Orientation Pos: degree well defined
-- statement:
--   **Choice independence.** Any two positive orientations assign the same degree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L96-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L96-L98

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_bf.hex_1f.Thm_SphereOddDegree_SphereOrientation_degree_well_defined

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)

theorem SphereOddDegree.SphereOrientationPos.degree_well_defined (o' : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) : o.degree hn f = o'.degree hn f := by sorry
