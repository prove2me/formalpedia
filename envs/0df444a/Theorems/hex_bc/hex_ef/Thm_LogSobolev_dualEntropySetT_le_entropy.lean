-- Prove2me | Theorems.hex_bc.hex_ef.Thm_LogSobolev_dualEntropySetT_le_entropy
-- name    : LogSobolev.dualEntropySetT_le_entropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:04.082068+00:00
-- url     : https://prove2.me/theorems/bcef8f37-e722-570e-b110-23ae66033a73
-- title:
--   Log Sobolev: dual Entropy Set T le entropy
-- statement:
--   The real elements of dualEntropySetT are bounded above by entropy.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L277-L305
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L277-L305

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.dualEntropySetT_le_entropy [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (x : EReal) (hx : x ∈ dualEntropySetT μ Y) :
    x ≤ (entropy μ Y : EReal) := by sorry
