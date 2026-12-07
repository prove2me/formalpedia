-- Prove2me | Theorems.hex_96.hex_17.Thm_GlobalTheory_CompanionTheory_Unfolding_rep_smul
-- name    : GlobalTheory.CompanionTheory.Unfolding.rep_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:25.91649+00:00
-- url     : https://prove2.me/theorems/961730af-6974-5eb1-ad62-361bdd8bf709
-- title:
--   Unfolding: rep smul
-- statement:
--   The Unfolding construction uses the rep smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L280-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L280-L286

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

theorem GlobalTheory.CompanionTheory.Unfolding.rep_smul (γ : Idx L → SL(2, ℤ)) (x : Bool × Idx L × ℤ) (w : ℍ) :
    rep γ x • w = (T ^ x.2.2 : SL(2, ℤ)) • (γ x.2.1 • w) := by sorry
