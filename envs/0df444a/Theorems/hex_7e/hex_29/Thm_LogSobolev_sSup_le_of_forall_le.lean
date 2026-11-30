-- Prove2me | Theorems.hex_7e.hex_29.Thm_LogSobolev_sSup_le_of_forall_le
-- name    : LogSobolev.sSup_le_of_forall_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:13.065865+00:00
-- url     : https://prove2.me/theorems/7e299f2a-4910-52d5-a04a-ce757931e9e6
-- title:
--   Log Sobolev: s Sup le of forall le
-- statement:
--   If S ⊆ EReal is nonempty and bounded above by a real value,
--       then sSup S is at most that bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L270-L274
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L270-L274

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.sSup_le_of_forall_le {S : Set EReal} {b : ℝ} (hb : ∀ x ∈ S, x ≤ (b : EReal)) :
    sSup S ≤ (b : EReal) := by sorry
