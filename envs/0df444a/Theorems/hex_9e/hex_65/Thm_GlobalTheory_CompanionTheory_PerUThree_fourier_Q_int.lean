-- Prove2me | Theorems.hex_9e.hex_65.Thm_GlobalTheory_CompanionTheory_PerUThree_fourier_Q_int
-- name    : GlobalTheory.CompanionTheory.PerUThree.fourier_Q_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:52.895095+00:00
-- url     : https://prove2.me/theorems/9e65db29-5418-5a2e-9d7b-16a03cdc7130
-- title:
--   Per UThree: fourier Q int
-- statement:
--   The Per UThree construction uses the fourier Q int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L307-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L307-L335

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d3.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentThirdPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThree

theorem GlobalTheory.CompanionTheory.PerUThree.fourier_Q_int {Ψ : M23 → ℂ} {h : M22} {S : 𝓢(E2, ℂ)} (hS : ∀ y : E2, S y = gx Ψ h y.ofLp)
    {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Integrable (fun r => 𝓕 (Qf Ψ h) r * ((|r| ^ (-σ) : ℝ) : ℂ)) := by sorry
