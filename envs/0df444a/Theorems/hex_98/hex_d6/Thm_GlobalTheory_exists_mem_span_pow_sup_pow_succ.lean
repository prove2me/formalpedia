-- Prove2me | Theorems.hex_98.hex_d6.Thm_GlobalTheory_exists_mem_span_pow_sup_pow_succ
-- name    : GlobalTheory.exists_mem_span_pow_sup_pow_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:38.652852+00:00
-- url     : https://prove2.me/theorems/98d6c9aa-bf1a-5138-805b-7e8874c18de8
-- title:
--   Global Theory: exists mem span pow sup pow succ
-- statement:
--   The Global Theory construction uses the exists mem span pow sup pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionBySetPowFreeOfCardPowNumberField.lean#L6-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionBySetPowFreeOfCardPowNumberField.lean#L6-L51

import Mathlib
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.exists_mem_span_pow_sup_pow_succ (F : Type) [Field F] [NumberField F] (w0 : Ideal (𝓞 F))
    (hmax : w0.IsMaximal) (hne : w0 ≠ ⊥) :
    ∃ π ∈ w0, ∀ j : ℕ, Ideal.span {π ^ j} ⊔ w0 ^ (j + 1) = w0 ^ j := by sorry
