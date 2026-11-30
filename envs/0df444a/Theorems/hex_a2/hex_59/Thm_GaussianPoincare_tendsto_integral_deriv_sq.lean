-- Prove2me | Theorems.hex_a2.hex_59.Thm_GaussianPoincare_tendsto_integral_deriv_sq
-- name    : GaussianPoincare.tendsto_integral_deriv_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:47.272203+00:00
-- url     : https://prove2.me/theorems/a259a2c3-3aec-5289-9ed8-da95ff9b8c0c
-- title:
--   Gaussian Poincare: tendsto integral deriv sq
-- statement:
--   Expectations of (f')² under the law of Sₙ converge to expectations under Gaussian.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L356-L362
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L356-L362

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

theorem GaussianPoincare.tendsto_integral_deriv_sq {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure) atTop
      (𝓝 (∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by sorry
