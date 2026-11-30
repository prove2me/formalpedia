-- Prove2me | Theorems.hex_a1.hex_ff.Thm_TaylorBound_taylor_diff_abs_bound
-- name    : TaylorBound.taylor_diff_abs_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:35.193686+00:00
-- url     : https://prove2.me/theorems/a1ffc233-4917-53f7-8931-129ad68e40b1
-- title:
--   Taylor Bound: taylor diff abs bound
-- statement:
--   The key bound: |f(a⁺) - f(a⁻)| ≤ (2/√n)|f'(Sₙ)| + 4K/n
--
--   This is a simplified version using direct estimates.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L376-L505
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L376-L505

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

theorem TaylorBound.taylor_diff_abs_bound {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (x : RademacherSpace n) (hx : x 0 = 1 ∨ x 0 = -1) :
    |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤
    2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| +
    4 * secondDerivBound f hf / n := by sorry
