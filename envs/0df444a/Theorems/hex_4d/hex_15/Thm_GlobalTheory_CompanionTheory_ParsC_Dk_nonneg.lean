-- Prove2me | Theorems.hex_4d.hex_15.Thm_GlobalTheory_CompanionTheory_ParsC_Dk_nonneg
-- name    : GlobalTheory.CompanionTheory.ParsC.Dk_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:41.157711+00:00
-- url     : https://prove2.me/theorems/4d15932e-063f-5b3c-9a64-4453248d1950
-- title:
--   Pars C: Dk nonneg
-- statement:
--   The Pars C construction uses the Dk nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L107-L108

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC

theorem GlobalTheory.CompanionTheory.ParsC.Dk_nonneg (N : ℕ) (κ : M22) : 0 ≤ Dk N κ := by sorry
