-- Prove2me | Theorems.hex_ab.hex_ce.Thm_GlobalTheory_CompanionTheory_ParsC_cov
-- name    : GlobalTheory.CompanionTheory.ParsC.cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:44.384313+00:00
-- url     : https://prove2.me/theorems/abce33fb-e984-5b8e-b738-6c8ad92672ac
-- title:
--   Pars C: cov
-- statement:
--   The Pars C construction uses the cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean#L58-L81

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

theorem GlobalTheory.CompanionTheory.ParsC.cov : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : M22), (Matrix.of κ).det ≠ 0 → ∀ φ : V2 → E,
    (∫ z, φ (mv κ z)) = ((‖(Matrix.of κ).det‖ ^ 2)⁻¹ : ℝ) • (∫ y, φ y) ∧ (Integrable φ → Integrable (fun z => φ (mv κ z))) := by sorry
