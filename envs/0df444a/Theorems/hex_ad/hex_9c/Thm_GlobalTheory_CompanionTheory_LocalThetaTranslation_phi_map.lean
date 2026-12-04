-- Prove2me | Theorems.hex_ad.hex_9c.Thm_GlobalTheory_CompanionTheory_LocalThetaTranslation_phi_map
-- name    : GlobalTheory.CompanionTheory.LocalThetaTranslation.phi_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:37:00.830459+00:00
-- url     : https://prove2.me/theorems/ad9cceb5-525b-583c-ad7d-f5ddfd2e4cfb
-- title:
--   Local Theta Translation: phi map
-- statement:
--   The Local Theta Translation construction uses the phi map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConjEqSign.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConjEqSign.lean#L26-L29

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_20.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjEqSign
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalThetaTranslation

theorem GlobalTheory.CompanionTheory.LocalThetaTranslation.phi_map (n : ℕ) {R : Type} [CommRing R] (c : R →+* R) : (GlobalTheory.Tw.Phi n R).map c = GlobalTheory.Tw.Phi n R := by sorry
