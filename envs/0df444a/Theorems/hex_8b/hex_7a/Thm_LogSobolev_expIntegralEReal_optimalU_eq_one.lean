-- Prove2me | Theorems.hex_8b.hex_7a.Thm_LogSobolev_expIntegralEReal_optimalU_eq_one
-- name    : LogSobolev.expIntegralEReal_optimalU_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:00.942894+00:00
-- url     : https://prove2.me/theorems/8b7a59de-d9e1-5e5b-8d71-d69d887846f3
-- title:
--   Log Sobolev: exp Integral EReal optimal U eq one
-- statement:
--   E[e^{optimalU}] = 1 when Y ≥ 0 a.e. and E[Y] > 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L98-L128
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L98-L128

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

theorem LogSobolev.expIntegralEReal_optimalU_eq_one [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ) :
    expIntegralEReal μ (optimalU Y (∫ ω, Y ω ∂μ)) = 1 := by sorry
