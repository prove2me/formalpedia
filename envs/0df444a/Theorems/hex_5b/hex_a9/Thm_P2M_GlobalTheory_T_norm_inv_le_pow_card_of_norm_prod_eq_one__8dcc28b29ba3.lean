-- Prove2me | Theorems.hex_5b.hex_a9.Thm_P2M_GlobalTheory_T_norm_inv_le_pow_card_of_norm_prod_eq_one__8dcc28b29ba3
-- name    : P2M_GlobalTheory_T_norm_inv_le_pow_card_of_norm_prod_eq_one__8dcc28b29ba3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:51.061549+00:00
-- url     : https://prove2.me/theorems/5ba9ade6-82ed-58c3-8d6b-67b4c98085ac
-- title:
--   P2 M Global Theory T norm inv le pow card of norm prod eq one  8dcc28b29ba3: P2 M Global Theory T norm inv le pow card of norm prod eq one  8dcc28b29ba3
-- statement:
--   The P2 M Global Theory T norm inv le pow card of norm prod eq one  8dcc28b29ba3 construction uses the P2 M Global Theory T norm inv le pow card of norm prod eq one  8dcc28b29ba3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormInvLePowCardOfNormProdEqOneStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormInvLePowCardOfNormProdEqOneStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ff.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormInvLePowCardOfNormProdEqOne
import Mathlib
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormInvLePowCardOfNormProdEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_norm_inv_le_pow_card_of_norm_prod_eq_one__8dcc28b29ba3 : ∀ (B : Multiset ℂˣ) (M : ℝ), 1 ≤ M → (∀ b ∈ B, ‖(b : ℂ)‖ ≤ M) → ‖(B.map fun b : ℂˣ => (b : ℂ)).prod‖ = 1 → ∀ b ∈ B, ‖((b⁻¹ : ℂˣ) : ℂ)‖ ≤ M ^ B.card := by sorry

alias «GlobalTheory».«T».«norm_inv_le_pow_card_of_norm_prod_eq_one'» := P2M_GlobalTheory_T_norm_inv_le_pow_card_of_norm_prod_eq_one__8dcc28b29ba3
