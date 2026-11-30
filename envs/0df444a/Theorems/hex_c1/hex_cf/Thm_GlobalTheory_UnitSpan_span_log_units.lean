-- Prove2me | Theorems.hex_c1.hex_cf.Thm_GlobalTheory_UnitSpan_span_log_units
-- name    : GlobalTheory.UnitSpan.span_log_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:29.381628+00:00
-- url     : https://prove2.me/theorems/c1cf5564-e26e-43e4-84ed-106498f03001
-- title:
--   Unit Span: span log units
-- statement:
--   The Unit Span construction uses the span log units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogarithmSpanning.lean#L30-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogarithmSpanning.lean#L30-L60

import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrderStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanning
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.UnitSpan

theorem GlobalTheory.UnitSpan.span_log_units : ∀ (K : Type) [CommRing K] [IsDomain K] [CharZero K] [Module.Finite ℤ K] (c : (K →+* ℂ) → ℝ),
    (∀ τ, c ((starRingEnd ℂ).comp τ) = c τ) → ∑ᶠ τ, c τ = 0 →
    ∃ (m : ℕ) (a : Fin m → Kˣ) (r : Fin m → ℝ), ∀ τ, c τ = ∑ j, r j * Real.log (‖τ (a j : K)‖ ^ 2) := by sorry
