-- Prove2me | Theorems.hex_74.hex_84.Thm_GlobalTheory_AlmostEt_exists_derOn_ext
-- name    : GlobalTheory.AlmostEt.exists_derOn_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:28.31267+00:00
-- url     : https://prove2.me/theorems/74842d89-6cc0-5854-afb9-39d72895cfb1
-- title:
--   Almost Et: exists der On ext
-- statement:
--   The Almost Et construction uses the exists der On ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L162-L167

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_68.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnExtensionCubeDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
variable {B C : Subalgebra A S} {tr : S → S} {n : ℕ} {a b : Fin n → S} {e : S} {D : S → M}

theorem GlobalTheory.AlmostEt.exists_derOn_ext : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M]
    [Module S M] (B C : Subalgebra A S) (tr : S → S) (n : ℕ) (a b : Fin n → S) (e : S),
    IsTrData B C tr a b e → ∀ D : S → M, IsDerOn B D →
      ∃ D' : S → M, IsDerOn C D' ∧ ∀ β ∈ B, D' β = (e ^ 3) • D β := by sorry
