-- Prove2me | Theorems.hex_c5.hex_52.Thm_TaylorBound_integrable_deriv_abs
-- name    : TaylorBound.integrable_deriv_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:44.806185+00:00
-- url     : https://prove2.me/theorems/c55291b2-aba5-5bc6-94a0-668a9de2fb57
-- title:
--   Taylor Bound: integrable deriv abs
-- statement:
--   Integrability of the absolute value of the derivative.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L567-L577
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L567-L577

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

theorem TaylorBound.integrable_deriv_abs (n : ℕ) {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Integrable (fun x : RademacherSpace n => |deriv f (rademacherSumProd n x)|)
      (rademacherProductMeasure n) := by sorry
