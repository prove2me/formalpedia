-- Prove2me | Theorems.hex_4b.hex_46.Thm_GlobalTheory_AlmostEt_derOn_killed_sq
-- name    : GlobalTheory.AlmostEt.derOn_killed_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:41.302209+00:00
-- url     : https://prove2.me/theorems/4b46de0e-0102-51ee-9a6d-96010392def5
-- title:
--   Almost Et: der On killed sq
-- statement:
--   The Almost Et construction uses the der On killed sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnVanishingOnSubalgebraKilledSq.lean#L8-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnVanishingOnSubalgebraKilledSq.lean#L8-L54

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnVanishingOnSubalgebraKilledSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.derOn_killed_sq : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M]
    [Module S M] (B C : Subalgebra A S) (tr : S → S) (n : ℕ) (a b : Fin n → S) (e : S),
    IsTrData B C tr a b e → ∀ D : S → M, IsDerOn C D → (∀ β ∈ B, D β = 0) →
      ∀ x ∈ C, (e * e) • D x = 0 := by sorry
