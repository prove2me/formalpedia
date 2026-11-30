-- Prove2me | Theorems.hex_93.hex_4d.Thm_GlobalTheory_AlmostEt_derOn_adjoin_mem_span
-- name    : GlobalTheory.AlmostEt.derOn_adjoin_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:30.500255+00:00
-- url     : https://prove2.me/theorems/934d90c2-fbc4-5c59-b34f-3c380f09f025
-- title:
--   Almost Et: der On adjoin mem span
-- statement:
--   The Almost Et construction uses the der On adjoin mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnAdjoinMemSpanImage.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnAdjoinMemSpanImage.lean#L8-L18

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_0d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImage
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

theorem GlobalTheory.AlmostEt.derOn_adjoin_mem_span : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup M] [Module S M] (s : Set S) (D : S → M), IsDerOn (Algebra.adjoin A s) D →
    ∀ x ∈ Algebra.adjoin A s, D x ∈ Submodule.span S (D '' s) := by sorry
