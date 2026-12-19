-- Prove2me | Theorems.hex_cd.hex_97.Thm_UpperTheory_ConvolutionTheory_L1_lactGen
-- name    : UpperTheory.ConvolutionTheory.L1.lactGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:50:19.444146+00:00
-- url     : https://prove2.me/theorems/cd97a683-4e35-5bc9-ba8c-7db5648f5724
-- title:
--   L1: lact Gen
-- statement:
--   The L1 construction uses the lact Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/LactGen.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/LactGen.lean#L159-L162

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_d9.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactLaws
import Definitions.hex_f4.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmoothAlt
import Definitions.hex_aa.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactSpec
import Definitions.hex_ab.hex_34.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.L1.lactGen :
    UpperTheory.ConvolutionTheory.L1.LactGen := by sorry
