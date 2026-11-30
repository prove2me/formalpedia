-- Prove2me | Theorems.hex_66.hex_2d.Thm_GlobalTheory_T_norm_root_le_card_mul_bound_of_esymm_norm_le
-- name    : GlobalTheory.T.norm_root_le_card_mul_bound_of_esymm_norm_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:19.357852+00:00
-- url     : https://prove2.me/theorems/662d4e25-22e7-4cc2-b933-ae69e8282284
-- title:
--   T: norm root le card mul bound of esymm norm le
-- statement:
--   The T construction uses the norm root le card mul bound of esymm norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeCardMulBoundOfEsymmNormLeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeCardMulBoundOfEsymmNormLeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_83.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeCardMulBoundOfEsymmNormLe
import Mathlib
import Definitions.hex_a2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeCardMulBoundOfEsymmNormLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_root_le_card_mul_bound_of_esymm_norm_le : ∀ (n : ℕ) (B : Multiset ℂˣ) (M : ℝ), B.card = n → 1 ≤ M → (∀ j, 1 ≤ j → j ≤ n → ‖(B.map fun b : ℂˣ => (b : ℂ)).esymm j‖ ≤ M) → ∀ b ∈ B, ‖(b : ℂ)‖ ≤ n * M := by sorry
