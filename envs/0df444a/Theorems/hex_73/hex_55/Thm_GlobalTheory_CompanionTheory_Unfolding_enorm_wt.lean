-- Prove2me | Theorems.hex_73.hex_55.Thm_GlobalTheory_CompanionTheory_Unfolding_enorm_wt
-- name    : GlobalTheory.CompanionTheory.Unfolding.enorm_wt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:05.325484+00:00
-- url     : https://prove2.me/theorems/735550b5-0004-559f-bfbf-9ab2af619c0f
-- title:
--   Unfolding: enorm wt
-- statement:
--   The Unfolding construction uses the enorm wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L183-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L183-L185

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

theorem GlobalTheory.CompanionTheory.Unfolding.enorm_wt {β : ℍ → ℝ} (hβ : IsWt L β) (w : ℍ) (x : ℂ) :
    ‖(β w : ℂ) * x‖ₑ = ENNReal.ofReal (β w) * ‖x‖ₑ := by sorry
