-- Prove2me | Theorems.hex_61.hex_5e.Thm_GlobalTheory_AlmostEt_trExtDer_isDerOn
-- name    : GlobalTheory.AlmostEt.trExtDer_isDerOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:07:15.591554+00:00
-- url     : https://prove2.me/theorems/615eefbf-cb6d-41e8-8b60-f68c97f2f741
-- title:
--   Almost Et: tr Ext Der is Der On
-- statement:
--   The Almost Et construction uses the tr Ext Der is Der On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L119-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L119-L148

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

theorem GlobalTheory.AlmostEt.trExtDer_isDerOn (h : IsTrData B C tr a b e) (hD : IsDerOn B D) :
    IsDerOn C (trExtDer tr a b e D) := by sorry
