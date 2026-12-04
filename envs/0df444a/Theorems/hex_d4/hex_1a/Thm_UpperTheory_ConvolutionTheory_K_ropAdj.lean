-- Prove2me | Theorems.hex_d4.hex_1a.Thm_UpperTheory_ConvolutionTheory_K_ropAdj
-- name    : UpperTheory.ConvolutionTheory.K.ropAdj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:47:50.069462+00:00
-- url     : https://prove2.me/theorems/d41a30a9-0749-5675-abd1-ee079684f24c
-- title:
--   K: rop Adj
-- statement:
--   The K construction uses the rop Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/RopAdj.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/RopAdj.lean#L7-L13

import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint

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

theorem UpperTheory.ConvolutionTheory.K.ropAdj :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (f : CC K n),
      ContinuousLinearMap.adjoint (Rop μ f) = Rop μ (ccStar f) := by sorry
