-- Prove2me | Theorems.hex_8a.hex_e7.Thm_GlobalTheory_CompanionTheory_ParsC_integral_w5mv
-- name    : GlobalTheory.CompanionTheory.ParsC.integral_w5mv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:54.155242+00:00
-- url     : https://prove2.me/theorems/8ae7f619-0967-5aab-982f-78f89573ef11
-- title:
--   Pars C: integral w5mv
-- statement:
--   The Pars C construction uses the integral w5mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L113-L115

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

theorem GlobalTheory.CompanionTheory.ParsC.integral_w5mv (κ : M22) (h : (Matrix.of κ).det ≠ 0) :
    ∫ z : V2, w5 (mv κ z) = (‖(Matrix.of κ).det‖ ^ 2)⁻¹ * ∫ y, w5 y := by sorry
