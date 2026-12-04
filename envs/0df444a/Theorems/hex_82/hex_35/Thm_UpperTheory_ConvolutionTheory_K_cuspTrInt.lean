-- Prove2me | Theorems.hex_82.hex_35.Thm_UpperTheory_ConvolutionTheory_K_cuspTrInt
-- name    : UpperTheory.ConvolutionTheory.K.cuspTrInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:07.192624+00:00
-- url     : https://prove2.me/theorems/8235e1b6-51f1-534d-8138-895923520352
-- title:
--   K: cusp Tr Int
-- statement:
--   The K construction uses the cusp Tr Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/CuspTrInt.lean#L17-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/CuspTrInt.lean#L17-L90

import Definitions.hex_12.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_HsOfKer
import Definitions.hex_5c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TraceKer
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Definitions.hex_d7.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopPc
import Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
import Definitions.hex_4b.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KvCont
import Definitions.hex_70.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwAdj
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtBasic
import Definitions.hex_af.hex_42.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_NormLeOfSq
import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_85.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CuspTrInt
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

theorem UpperTheory.ConvolutionTheory.K.cuspTrInt :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (θ : Twist μ) (f a g : CC K n) (M : L2 μ →L[ℂ] L2 μ),
      CuspDecay μ a → CuspDecay μ (ccStar g) → M ∘L Pc μ = Pc μ ∘L M → Rop μ f = Rop μ a ∘L M ∘L Rop μ g →
      Integrable (fun y : RightCosetSpace (Gam K n) =>
        ⟪Pc μ (kv μ a (Quotient.out y)), M (Pc μ (kv μ (ccStar g) (θ.e (Quotient.out y))))⟫_ℂ) (quotientMeasure (Gam K n) μ) ∧
      cuspTr μ θ f = ∫ y : RightCosetSpace (Gam K n),
        ⟪Pc μ (kv μ a (Quotient.out y)), M (Pc μ (kv μ (ccStar g) (θ.e (Quotient.out y))))⟫_ℂ ∂quotientMeasure (Gam K n) μ := by sorry
