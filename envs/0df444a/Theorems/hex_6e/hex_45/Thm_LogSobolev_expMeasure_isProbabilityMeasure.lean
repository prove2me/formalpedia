-- Prove2me | Theorems.hex_6e.hex_45.Thm_LogSobolev_expMeasure_isProbabilityMeasure
-- name    : LogSobolev.expMeasure_isProbabilityMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:03.95483+00:00
-- url     : https://prove2.me/theorems/6e45fd2a-0c6f-5eb5-96c5-6939ebc2e2d2
-- title:
--   Log Sobolev: exp Measure is Probability Measure
-- statement:
--   If ∫ e^U dμ = 1, then expMeasure μ U is a probability measure
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L227-L238
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L227-L238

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

theorem LogSobolev.expMeasure_isProbabilityMeasure [IsProbabilityMeasure μ]
    (U : Ω → ℝ)
    (hU_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hU_exp_integrable : Integrable (fun ω => exp (U ω)) μ) :
    IsProbabilityMeasure (expMeasure μ U) := by sorry
