-- Prove2me | Theorems.hex_95.hex_b8.Thm_GlobalTheory_norm_inv_le_pow_card_of_norm_prod_eq_one
-- name    : GlobalTheory.norm_inv_le_pow_card_of_norm_prod_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:33:48.910688+00:00
-- url     : https://prove2.me/theorems/95b86c75-d760-5e83-ba5d-ee51e9ba3bd4
-- title:
--   Global Theory: norm inv le pow card of norm prod eq one
-- statement:
--   The Global Theory construction uses the norm inv le pow card of norm prod eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormInvLePowCardOfNormProdEqOne.lean#L5-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormInvLePowCardOfNormProdEqOne.lean#L5-L27

import Mathlib
import Definitions.hex_ff.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormInvLePowCardOfNormProdEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.norm_inv_le_pow_card_of_norm_prod_eq_one :
    ∀ (B : Multiset ℂˣ) (M : ℝ), 1 ≤ M → (∀ b ∈ B, ‖(b : ℂ)‖ ≤ M) →
      ‖(B.map fun b : ℂˣ => (b : ℂ)).prod‖ = 1 → ∀ b ∈ B, ‖((b⁻¹ : ℂˣ) : ℂ)‖ ≤ M ^ B.card := by sorry
