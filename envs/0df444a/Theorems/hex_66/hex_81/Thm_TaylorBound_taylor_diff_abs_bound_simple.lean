-- Prove2me | Theorems.hex_66.hex_81.Thm_TaylorBound_taylor_diff_abs_bound_simple
-- name    : TaylorBound.taylor_diff_abs_bound_simple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:37.977666+00:00
-- url     : https://prove2.me/theorems/6681f06d-dc32-57d7-9f45-d66709c12791
-- title:
--   Taylor Bound: taylor diff abs bound simple
-- statement:
--   Simplified bound using only the derivative bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L510-L548
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L510-L548

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]

theorem TaylorBound.taylor_diff_abs_bound_simple {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (x : RademacherSpace n) :
    |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤
    2 * firstDerivBound f hf / Real.sqrt n := by sorry
