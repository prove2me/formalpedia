-- Prove2me | Theorems.hex_4d.hex_98.Thm_LogSobolev_optimalU_mul_Y_real_ae
-- name    : LogSobolev.optimalU_mul_Y_real_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:13.90982+00:00
-- url     : https://prove2.me/theorems/4d98b82b-42ab-5a69-a762-6ce62212b8ef
-- title:
--   Log Sobolev: optimal U mul Y real ae
-- statement:
--   Under Y ≥ 0 a.e., (optimalU * Y) takes real values a.e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L163-L173
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L163-L173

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

theorem LogSobolev.optimalU_mul_Y_real_ae (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y) (mean : ℝ) :
    ∀ᵐ ω ∂μ, ∃ r : ℝ, (optimalU Y mean ω) * (Y ω : EReal) = r := by sorry
