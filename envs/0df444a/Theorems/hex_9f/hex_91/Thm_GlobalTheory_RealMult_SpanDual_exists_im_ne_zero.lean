-- Prove2me | Theorems.hex_9f.hex_91.Thm_GlobalTheory_RealMult_SpanDual_exists_im_ne_zero
-- name    : GlobalTheory.RealMult.SpanDual.exists_im_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:35.411243+00:00
-- url     : https://prove2.me/theorems/9f919c8a-8987-52d9-8476-33157034e9fc
-- title:
--   Span Dual: exists im ne zero
-- statement:
--   The Span Dual construction uses the exists im ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRealMultiplicationSpan.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRealMultiplicationSpan.lean#L8-L37

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_6b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.RealMult
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.SpanDual

theorem GlobalTheory.RealMult.SpanDual.exists_im_ne_zero {n : ℕ} (hn : 0 < n) (Λ : Submodule ℤ (Fin n → ℂ))
    (hspan : Submodule.span ℝ (Λ : Set (Fin n → ℂ)) = ⊤) (h : Fin n → ℝ) (hpos : ∀ j, 0 < h j) :
    ∃ l ∈ Λ, ∃ l' ∈ Λ, (∑ j, (h j : ℂ) * (l j * starRingEnd ℂ (l' j))).im ≠ 0 := by sorry
