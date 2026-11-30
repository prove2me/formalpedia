-- Prove2me | Theorems.hex_cf.hex_7b.Thm_sharp_global_curvature_for_box_constrained_quadratic_value
-- name    : sharp_global_curvature_for_box_constrained_quadratic_value
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:39:43.828274+00:00
-- url     : https://prove2.me/theorems/cf7b720a-652e-51dd-b334-35564bcf96c1
-- title:
--   Exact strong convexity of a clipped quadratic value function
-- statement:
--   Consider a finite weighted separable quadratic cost with positive weights and quadratic coefficients, box constraints, and a fixed weighted total in a nondegenerate interval. The exact global strong-convexity modulus of the optimum cost as a function of that total is 1/C, where C is the maximum sum of wᵢ/aᵢ over coordinates that are free on a common multiplier interval.
-- source:
--   Formalized research result, inventory entry S03-03.

import Definitions.hex_68.hex_e4.Def_B66S0303
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
open S0303

theorem sharp_global_curvature_for_box_constrained_quadratic_value {ι : Type*} [Fintype ι] (b : Box ι) (nondegenerate : total b b.l<total b b.u) : ∃ C : ℝ, 0<C ∧ IsGreatest (Set.range (slope b)) C ∧ IsGreatest (admissibleCurvatures b) (1/C) := by sorry
