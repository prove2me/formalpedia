-- Prove2me | Theorems.hex_d0.hex_cd.Thm_GlobalTheory_span_map_inf_eq_bot_of_inf_eq_bot
-- name    : GlobalTheory.span_map_inf_eq_bot_of_inf_eq_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:25.149798+00:00
-- url     : https://prove2.me/theorems/d0cd5615-4b35-44cd-84f2-cd2ac3d87172
-- title:
--   Global Theory: span map inf eq bot of inf eq bot
-- statement:
--   The Global Theory construction uses the span map inf eq bot of inf eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanExtendScalarsInfEqBotOfInfEqBot.lean#L5-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanExtendScalarsInfEqBotOfInfEqBot.lean#L5-L56

import Mathlib
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanExtendScalarsInfEqBotOfInfEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.span_map_inf_eq_bot_of_inf_eq_bot : ∀ {k : Type} [Field k] {L : Type} [Field L] (f : k →+* L)
    {a : ℕ} (W₁ W₂ : Submodule k (Fin a → k)), W₁ ⊓ W₂ = ⊥ →
    Submodule.span L ((fun v => f ∘ v) '' (W₁ : Set (Fin a → k))) ⊓
      Submodule.span L ((fun v => f ∘ v) '' (W₂ : Set (Fin a → k))) = ⊥ := by sorry
