-- Prove2me | Theorems.hex_ae.hex_a1.Thm_GlobalTheory_T_unit_log_span_trace_zero
-- name    : GlobalTheory.T.unit_log_span_trace_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:17.357163+00:00
-- url     : https://prove2.me/theorems/aea1e6e1-a248-49ff-93ab-b476bd7f3de1
-- title:
--   T: unit log span trace zero
-- statement:
--   The T construction uses the unit log span trace zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogSpanTraceZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogSpanTraceZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZero
import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unit_log_span_trace_zero : ∀ (F : Type) [Field F] [NumberField F] (c : (F →+* ℂ) → ℝ), (∀ σ, c ((starRingEnd ℂ).comp σ) = c σ) → ∑ σ, c σ = 0 → ∃ (m : ℕ) (u : Fin m → (𝓞 F)ˣ) (r : Fin m → ℝ), ∀ σ, c σ = ∑ j, r j * Real.log (‖σ ((u j : 𝓞 F) : F)‖ ^ 2) := by sorry
