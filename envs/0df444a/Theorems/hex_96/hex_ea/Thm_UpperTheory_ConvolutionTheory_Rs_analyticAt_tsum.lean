-- Prove2me | Theorems.hex_96.hex_ea.Thm_UpperTheory_ConvolutionTheory_Rs_analyticAt_tsum
-- name    : UpperTheory.ConvolutionTheory.Rs.analyticAt_tsum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:35:19.607264+00:00
-- url     : https://prove2.me/theorems/96eaf337-270d-5020-8810-57ce7adccc6f
-- title:
--   Rs: analytic At tsum
-- statement:
--   The Rs construction uses the analytic At tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/AnalyticAtTsum.lean#L16-L30

import Definitions.hex_6b.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsRigClosed
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Rs
open PositivityTheory.RgJS

theorem UpperTheory.ConvolutionTheory.Rs.analyticAt_tsum {W A B : Type} [Fintype A] [Fintype B] (q : W → ℕ) (hq : ∀ w, 2 ≤ q w) (α : W → A → ℂ) (β : W → B → ℂ)
    (h : ∀ σ : ℝ, 1 < σ → Summable fun p => ‖lterm q α β σ p‖) (σ : ℝ) (hσ : 1 < σ) :
    AnalyticAt ℂ (fun s => ∑' p, lterm q α β s p) σ := by sorry
