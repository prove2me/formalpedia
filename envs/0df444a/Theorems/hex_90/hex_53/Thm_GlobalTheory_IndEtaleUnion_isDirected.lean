-- Prove2me | Theorems.hex_90.hex_53.Thm_GlobalTheory_IndEtaleUnion_isDirected
-- name    : GlobalTheory.IndEtaleUnion.isDirected
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:36.871404+00:00
-- url     : https://prove2.me/theorems/9053d79d-06ff-4d10-b3c5-c48988874bda
-- title:
--   Ind Etale Union: is Directed
-- statement:
--   The Ind Etale Union construction uses the is Directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIndEtaleOfForallFinset.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIndEtaleOfForallFinset.lean#L35-L50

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

theorem GlobalTheory.IndEtaleUnion.isDirected
    (h : ∀ s : Finset S, ∃ T : Subalgebra A S, Algebra.Etale A T ∧ (s : Set S) ⊆ T) :
    IsDirectedOrder (EtaleSub A S) := by sorry
