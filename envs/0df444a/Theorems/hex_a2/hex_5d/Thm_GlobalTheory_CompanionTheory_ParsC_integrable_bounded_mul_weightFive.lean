-- Prove2me | Theorems.hex_a2.hex_5d.Thm_GlobalTheory_CompanionTheory_ParsC_integrable_bounded_mul_weightFive
-- name    : GlobalTheory.CompanionTheory.ParsC.integrable_bounded_mul_weightFive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:44.372372+00:00
-- url     : https://prove2.me/theorems/a25d52d3-c555-5ab1-b653-27bfb88cfc80
-- title:
--   Pars C: integrable bounded mul weight Five
-- statement:
--   The Pars C construction uses the integrable bounded mul weight Five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L117-L121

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

theorem GlobalTheory.CompanionTheory.ParsC.integrable_bounded_mul_weightFive (κ : M22) (h : (Matrix.of κ).det ≠ 0) (W : ℂ → ℝ) (hW : Continuous W) (B : ℝ) (hB : ∀ w, |W w| ≤ B) :
    Integrable (fun z : V2 => W (z 0) * w5 (mv κ z)) := by sorry
