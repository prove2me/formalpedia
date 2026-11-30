-- Prove2me | Theorems.hex_d3.hex_6a.Thm_GaussianPoincare_tendsto_integral_deriv_abs
-- name    : GaussianPoincare.tendsto_integral_deriv_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:35.615602+00:00
-- url     : https://prove2.me/theorems/d36a173d-fcb9-5df4-af1e-8d4bd1965624
-- title:
--   Gaussian Poincare: tendsto integral deriv abs
-- statement:
--   Expectations of |f'| under the law of Sₙ converge to expectations under Gaussian.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L365-L371
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L365-L371

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.tendsto_integral_deriv_abs {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure) atTop
      (𝓝 (∫ x, |deriv f x| ∂stdGaussianMeasure)) := by sorry
