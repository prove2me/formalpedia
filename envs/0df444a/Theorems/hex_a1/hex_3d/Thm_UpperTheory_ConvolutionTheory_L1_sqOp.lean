-- Prove2me | Theorems.hex_a1.hex_3d.Thm_UpperTheory_ConvolutionTheory_L1_sqOp
-- name    : UpperTheory.ConvolutionTheory.L1.sqOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:43:29.67913+00:00
-- url     : https://prove2.me/theorems/a13d2f88-ba1c-51f0-9e6a-4147100f1df3
-- title:
--   L1: sq Op
-- statement:
--   The L1 construction uses the sq Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/IntPow.lean#L55-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/IntPow.lean#L55-L78

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_78.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CvBasic
import Definitions.hex_ab.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HomConv
import Definitions.hex_ec.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_AdjInt
import Definitions.hex_29.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_Unimod
import Definitions.hex_08.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_IntPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate

theorem UpperTheory.ConvolutionTheory.L1.sqOp :
    UpperTheory.ConvolutionTheory.L1.SqOp := by sorry
