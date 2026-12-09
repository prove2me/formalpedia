-- Prove2me | Theorems.hex_d3.hex_62.Thm_UpperTheory_ConvolutionTheory_Rs_bdd
-- name    : UpperTheory.ConvolutionTheory.Rs.bdd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:44:36.074263+00:00
-- url     : https://prove2.me/theorems/d362a070-298c-5f34-a864-19d6b6a32c9a
-- title:
--   Rs: bdd
-- statement:
--   The Rs construction uses the bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/NeZeroOne.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/NeZeroOne.lean#L11-L15

import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Definitions.hex_ef.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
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

theorem UpperTheory.ConvolutionTheory.Rs.bdd {F : ℂ → ℂ} (hF : ∀ σ : ℝ, 0 < σ → AnalyticAt ℂ F σ) : ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ‖F σ‖ ≤ M := by sorry
