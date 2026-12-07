-- Prove2me | Theorems.hex_4c.hex_2e.Thm_GlobalTheory_CompanionTheory_Unfolding_rep_bijective
-- name    : GlobalTheory.CompanionTheory.Unfolding.rep_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:53.915031+00:00
-- url     : https://prove2.me/theorems/4c2e5aa4-d5f5-5458-852c-6096d02a2ff0
-- title:
--   Unfolding: rep bijective
-- statement:
--   The Unfolding construction uses the rep bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L79-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L79-L140

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}

theorem GlobalTheory.CompanionTheory.Unfolding.rep_bijective (hL : 2 ≤ L) {γ : Idx L → SL(2, ℤ)}
    (hγ : ∀ p, γ p 1 0 = L * p.1.2 ∧ γ p 1 1 = p.1.1) :
    Function.Bijective (fun x => (⟨rep γ x, rep_mem hγ x⟩ : Gamma0 L)) := by sorry
