-- Prove2me | Theorems.hex_b2.hex_69.Thm_GlobalTheory_SkewCount_card_skew_traceless
-- name    : GlobalTheory.SkewCount.card_skew_traceless
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:14.406293+00:00
-- url     : https://prove2.me/theorems/b26979bc-cdfc-5b21-9933-3a6f6e211fb4
-- title:
--   Skew Count: card skew traceless
-- statement:
--   The Skew Count construction uses the card skew traceless property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L164-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L164-L247

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SkewCount

theorem GlobalTheory.SkewCount.card_skew_traceless :
    ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (τ : R →+* R) (k : Subring R)
      (w : R) (Hb H' : Matrix n n R) (q : ℕ), (∀ x ∈ k, τ x = x) → w + τ w = 1 →
      IsUnit (w - τ w) → (∀ x : R, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) →
      (∀ x ∈ k, x ≠ 0 → ∃ y ∈ k, x * y = 1) → Nat.card k = q → Formalism.UG.cT τ Hb = Hb →
      Hb * H' = 1 →
      Nat.card {Y : Matrix n n R // Formalism.UG.cT τ Y * Hb + Hb * Y = 0 ∧ Y.trace = 0} =
        q ^ (Fintype.card n ^ 2 - 1) := by sorry
