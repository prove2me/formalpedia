-- Prove2me | Theorems.hex_9e.hex_89.Thm_GlobalTheory_SequenceFromIteration_exists_seq_of_step
-- name    : GlobalTheory.SequenceFromIteration.exists_seq_of_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:42:36.632587+00:00
-- url     : https://prove2.me/theorems/9e897896-a281-564b-a6f5-b733e1f103b9
-- title:
--   Sequence From Iteration: exists seq of step
-- statement:
--   The Sequence From Iteration construction uses the exists seq of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeqOfStep.lean#L5-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeqOfStep.lean#L5-L12

import Mathlib
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeqOfStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SequenceFromIteration

theorem GlobalTheory.SequenceFromIteration.exists_seq_of_step {A : Type} (P : ℕ → A → Prop) (Q : ℕ → A → A → Prop) (a₀ : A)
    (h₀ : P 0 a₀) (hstep : ∀ (n : ℕ) (a : A), P n a → ∃ b : A, P (n + 1) b ∧ Q n a b) :
    ∃ F : ℕ → A, F 0 = a₀ ∧ ∀ n : ℕ, P n (F n) ∧ Q n (F n) (F (n + 1)) := by sorry
