-- Prove2me | Theorems.hex_d5.hex_11.Thm_GlobalTheory_CompanionTheory_WeilPsi_wPsi
-- name    : GlobalTheory.CompanionTheory.WeilPsi.wPsi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:06.568899+00:00
-- url     : https://prove2.me/theorems/d511a30e-1211-5e23-bf52-403c70a9f0c7
-- title:
--   Weil Psi: w Psi
-- statement:
--   The Weil Psi construction uses the w Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L106-L109

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPsi

theorem GlobalTheory.CompanionTheory.WeilPsi.wPsi : Ad3.K.GL2LocalData.WPsi := by sorry
