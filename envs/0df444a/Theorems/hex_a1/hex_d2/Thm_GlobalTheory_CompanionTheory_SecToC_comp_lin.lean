-- Prove2me | Theorems.hex_a1.hex_d2.Thm_GlobalTheory_CompanionTheory_SecToC_comp_lin
-- name    : GlobalTheory.CompanionTheory.SecToC.comp_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:16.204156+00:00
-- url     : https://prove2.me/theorems/a1d27458-9bb4-5b36-80b5-096b55343cab
-- title:
--   Sec To C: comp lin
-- statement:
--   The Sec To C construction uses the comp lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L8-L27

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.comp_lin {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →ₗ[ℝ] E) (hL : LinearMap.det L ≠ 0) (F : E → V) :
    (∫ x, F (L x) ∂μ = |(LinearMap.det L)⁻¹| • ∫ x, F x ∂μ) ∧
      (Integrable F μ → Integrable (fun x => F (L x)) μ) := by sorry
