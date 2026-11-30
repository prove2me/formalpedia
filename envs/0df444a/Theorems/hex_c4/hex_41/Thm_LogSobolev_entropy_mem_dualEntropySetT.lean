-- Prove2me | Theorems.hex_c4.hex_41.Thm_LogSobolev_entropy_mem_dualEntropySetT
-- name    : LogSobolev.entropy_mem_dualEntropySetT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:09.569731+00:00
-- url     : https://prove2.me/theorems/c441307e-921c-5c56-8085-a05c00f0a3ce
-- title:
--   Log Sobolev: entropy mem dual Entropy Set T
-- statement:
--   The optimal T = Y gives value Ent(Y).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L231-L260
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L231-L260

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.entropy_mem_dualEntropySetT [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    (entropy μ Y : EReal) ∈ dualEntropySetT μ Y := by sorry
