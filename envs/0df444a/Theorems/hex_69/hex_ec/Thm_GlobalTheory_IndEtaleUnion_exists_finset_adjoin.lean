-- Prove2me | Theorems.hex_69.hex_ec.Thm_GlobalTheory_IndEtaleUnion_exists_finset_adjoin
-- name    : GlobalTheory.IndEtaleUnion.exists_finset_adjoin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:26.773857+00:00
-- url     : https://prove2.me/theorems/69ec0921-1ff1-5683-97c3-9c18f424a6fc
-- title:
--   Ind Etale Union: exists finset adjoin
-- statement:
--   The Ind Etale Union construction uses the exists finset adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIndEtaleOfForallFinset.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIndEtaleOfForallFinset.lean#L30-L33

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.IndEtaleUnion
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
variable {A S}

theorem GlobalTheory.IndEtaleUnion.exists_finset_adjoin (T : EtaleSub A S) :
    ∃ s : Finset S, Algebra.adjoin A (s : Set S) = T.1 := by sorry
