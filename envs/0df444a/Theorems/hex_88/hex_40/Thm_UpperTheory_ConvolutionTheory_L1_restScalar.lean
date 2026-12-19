-- Prove2me | Theorems.hex_88.hex_40.Thm_UpperTheory_ConvolutionTheory_L1_restScalar
-- name    : UpperTheory.ConvolutionTheory.L1.restScalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:08:03.670738+00:00
-- url     : https://prove2.me/theorems/8840f7dd-f4b9-542c-8c17-5f5ceb9e0410
-- title:
--   L1: rest Scalar
-- statement:
--   The L1 construction uses the rest Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/RestScalar.lean#L167-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/RestScalar.lean#L167-L215

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_51.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_RestScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1

theorem UpperTheory.ConvolutionTheory.L1.restScalar : RestScalar := by sorry
