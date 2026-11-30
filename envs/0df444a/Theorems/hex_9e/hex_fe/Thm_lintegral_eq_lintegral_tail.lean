-- Prove2me | Theorems.hex_9e.hex_fe.Thm_lintegral_eq_lintegral_tail
-- name    : lintegral_eq_lintegral_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:48.061134+00:00
-- url     : https://prove2.me/theorems/9efe2d31-acf0-59f4-8128-2875f5c73fd2
-- title:
--   lintegral eq lintegral tail: lintegral eq lintegral tail
-- statement:
--   The expected value of a non-negative random variable equals the integral
--       of its tail probabilities. This is the layer-cake formula.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L73-L76
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L73-L76

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_eq_lintegral_tail {μ : Measure Ω} {X : Ω → ℝ}
    (hX_meas : AEMeasurable X μ) (hX_nonneg : 0 ≤ᵐ[μ] X) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ = ∫⁻ t in Ioi 0, μ {ω | t ≤ X ω} := by sorry
