-- Prove2me | Theorems.hex_72.hex_74.Thm_LogSobolev_dualEntropySetT_bddAbove
-- name    : LogSobolev.dualEntropySetT_bddAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:52.858424+00:00
-- url     : https://prove2.me/theorems/7274f2f3-3d43-54c3-96a4-0b9a7f5e9fb3
-- title:
--   Log Sobolev: dual Entropy Set T bdd Above
-- statement:
--   dualEntropySetT is bounded above by entropy.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L316-L321
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L316-L321

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.dualEntropySetT_bddAbove [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    BddAbove (dualEntropySetT μ Y) := by sorry
