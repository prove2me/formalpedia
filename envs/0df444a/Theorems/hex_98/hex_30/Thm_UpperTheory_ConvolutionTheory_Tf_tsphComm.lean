-- Prove2me | Theorems.hex_98.hex_30.Thm_UpperTheory_ConvolutionTheory_Tf_tsphComm
-- name    : UpperTheory.ConvolutionTheory.Tf.tsphComm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:51:37.572903+00:00
-- url     : https://prove2.me/theorems/98301496-48d1-57d7-b8a1-f738b957a73d
-- title:
--   Tf: tsph Comm
-- statement:
--   The Tf construction uses the tsph Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/TsphComm.lean#L254-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/TsphComm.lean#L254-L277

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_29.hex_2a.Def_GroundTheory_AutomorphicForms_SphericalCommutative
import Definitions.hex_67.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TsphComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise

theorem UpperTheory.ConvolutionTheory.Tf.tsphComm :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w w' : Pl K),
      (∀ x y : GL (Fin n) (w.adicCompletion K), Commute (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x) (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) y)) ∧
      (w ≠ w' → ∀ (J : Subgroup (GL (Fin n) (w.adicCompletion K))) (x : GL (Fin n) (w.adicCompletion K)) (J' : Subgroup (GL (Fin n) (w'.adicCompletion K))) (x' : GL (Fin n) (w'.adicCompletion K)),
        IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))) → IsCompact (J : Set (GL (Fin n) (w.adicCompletion K))) → IsOpen (J' : Set (GL (Fin n) (w'.adicCompletion K))) →
        IsCompact (J' : Set (GL (Fin n) (w'.adicCompletion K))) → Commute (Hop μ w J x) (Hop μ w' J' x')) ∧
      ∀ i i', Commute (Tsph μ w i) (Tsph μ w' i') := by sorry
