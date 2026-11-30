-- Prove2me | Theorems.hex_ca.hex_20.Thm_LogSobolev_entropy_eq_zero_of_mean_zero
-- name    : LogSobolev.entropy_eq_zero_of_mean_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:17.416999+00:00
-- url     : https://prove2.me/theorems/ca20d057-cead-5d36-b349-61ba59401cd4
-- title:
--   Log Sobolev: entropy eq zero of mean zero
-- statement:
--   When E[Y] = 0, entropy is 0 and the constant U = 0 achieves this
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L406-L414
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L406-L414

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.entropy_eq_zero_of_mean_zero [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_zero : ∫ ω, Y ω ∂μ = 0) :
    entropy μ Y = 0 := by sorry
