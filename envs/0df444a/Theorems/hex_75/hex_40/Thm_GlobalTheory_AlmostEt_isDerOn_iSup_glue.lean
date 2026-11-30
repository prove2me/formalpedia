-- Prove2me | Theorems.hex_75.hex_40.Thm_GlobalTheory_AlmostEt_isDerOn_iSup_glue
-- name    : GlobalTheory.AlmostEt.isDerOn_iSup_glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:40.854906+00:00
-- url     : https://prove2.me/theorems/754089d4-4974-4d27-80fc-5fbd23e89cbc
-- title:
--   Almost Et: is Der On i Sup glue
-- statement:
--   The Almost Et construction uses the is Der On i Sup glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnISupOfCompatible.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnISupOfCompatible.lean#L8-L45

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_15.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatible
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

theorem GlobalTheory.AlmostEt.isDerOn_iSup_glue (A S M : Type) [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M]
    [Module S M] (B : ℕ → Subalgebra A S) (hB : Monotone B) (D : ℕ → S → M)
    (hDer : ∀ m, IsDerOn (B m) (D m)) (hcomp : ∀ m, ∀ x ∈ B m, D (m + 1) x = D m x) :
    ∃ D' : S → M, IsDerOn (⨆ m, B m) D' ∧ ∀ m, ∀ x ∈ B m, D' x = D m x := by sorry
