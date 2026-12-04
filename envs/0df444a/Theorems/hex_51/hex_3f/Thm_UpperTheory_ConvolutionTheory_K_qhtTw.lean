-- Prove2me | Theorems.hex_51.hex_3f.Thm_UpperTheory_ConvolutionTheory_K_qhtTw
-- name    : UpperTheory.ConvolutionTheory.K.qhtTw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:59:45.633184+00:00
-- url     : https://prove2.me/theorems/513f2f02-656d-5795-a459-031faa4c27d3
-- title:
--   K: qht Tw
-- statement:
--   The K construction uses the qht Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/QhtTw.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/QhtTw.lean#L7-L29

import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_02.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.K.qhtTw :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (θ : Twist μ),
      ∃ C : ℝ, ∃ c : ℕ, 0 ≤ C ∧ ∀ x : G1 K n, qht (θ.e x) ≤ C * qht x ^ c := by sorry
