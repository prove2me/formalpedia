-- Prove2me | Theorems.hex_da.hex_fa.Thm_GlobalTheory_CompanionTheory_Unfolding_ae_summable
-- name    : GlobalTheory.CompanionTheory.Unfolding.ae_summable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.787885+00:00
-- url     : https://prove2.me/theorems/dafa431e-127a-51c4-aaf6-a726d910d468
-- title:
--   Unfolding: ae summable
-- statement:
--   The Unfolding construction uses the ae summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L187-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L187-L202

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

theorem GlobalTheory.CompanionTheory.Unfolding.ae_summable {β : ℍ → ℝ} (hβ : IsWt L β) {h : ℍ → ℂ} (hm : Measurable h) (hi : Integrable h) :
    ∀ᵐ w, Summable fun γ : Gamma0 L => ‖(β w : ℂ) * h ((γ : SL(2, ℤ)) • w)‖ := by sorry
