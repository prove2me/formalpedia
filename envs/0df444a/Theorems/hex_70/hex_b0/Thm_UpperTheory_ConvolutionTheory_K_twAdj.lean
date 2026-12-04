-- Prove2me | Theorems.hex_70.hex_b0.Thm_UpperTheory_ConvolutionTheory_K_twAdj
-- name    : UpperTheory.ConvolutionTheory.K.twAdj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:25.691654+00:00
-- url     : https://prove2.me/theorems/70b0d9a2-66f8-54f3-ae22-08b12b3e26da
-- title:
--   K: tw Adj
-- statement:
--   The K construction uses the tw Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TwAdj.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TwAdj.lean#L8-L36

import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_70.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwAdj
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

theorem UpperTheory.ConvolutionTheory.K.twAdj :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (θ : Twist μ) (φ : L2 μ),
      (ContinuousLinearMap.adjoint θ.U φ : RightCosetSpace (Gam K n) → ℂ) =ᵐ[quotientMeasure (Gam K n) μ]
        fun y => (φ : RightCosetSpace (Gam K n) → ℂ) (mk (Gam K n) (θ.e (Quotient.out y))) := by sorry
