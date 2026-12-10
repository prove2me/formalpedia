-- Prove2me | Theorems.hex_82.hex_e0.Thm_UpperTheory_ConvolutionTheory_Rs_re_swap
-- name    : UpperTheory.ConvolutionTheory.Rs.re_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:41:00.372289+00:00
-- url     : https://prove2.me/theorems/82e03e7a-e386-5c21-b980-a0e24bd18f70
-- title:
--   Rs: re swap
-- statement:
--   The Rs construction uses the re swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/NeZeroOne.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AnalyticSeries/NeZeroOne.lean#L57-L64

import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_AnalyticAtTsum
import Definitions.hex_ef.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
variable {W X : Type} {q : W → ℕ} {d : X → ℕ} {A : ∀ x, W → Fin (d x) → ℂ}

theorem UpperTheory.ConvolutionTheory.Rs.re_swap (x y : X) (σ : ℝ) :
    (∑' p, lterm q (A y) (A x) σ p).re = (∑' p, lterm q (A x) (A y) σ p).re := by sorry
