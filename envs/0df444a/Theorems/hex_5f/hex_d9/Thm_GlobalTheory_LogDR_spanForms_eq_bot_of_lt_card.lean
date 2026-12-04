-- Prove2me | Theorems.hex_5f.hex_d9.Thm_GlobalTheory_LogDR_spanForms_eq_bot_of_lt_card
-- name    : GlobalTheory.LogDR.spanForms_eq_bot_of_lt_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:35:33.261656+00:00
-- url     : https://prove2.me/theorems/5fd9bef2-a00c-5c82-8051-4e2b203d09cc
-- title:
--   Log DR: span Forms eq bot of lt card
-- statement:
--   The Log DR construction uses the span Forms eq bot of lt card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanFormsEqBotOfLtCard.lean#L6-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanFormsEqBotOfLtCard.lean#L6-L23

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_f7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFormsEqBotOfLtCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR

theorem GlobalTheory.LogDR.spanForms_eq_bot_of_lt_card : ∀ (K : Type) [Field K] (n : ℕ) (x : Fin n → Kˣ)
    (M : Set K) (H : Set Ω[K⁄ℤ]) (a : ℕ), _root_.GlobalTheory.LogDR.IsCoord x → n < a →
    _root_.GlobalTheory.LogDR.spanForms M H a = ⊥ := by sorry
