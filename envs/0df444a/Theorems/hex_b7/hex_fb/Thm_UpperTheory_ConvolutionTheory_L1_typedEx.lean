-- Prove2me | Theorems.hex_b7.hex_fb.Thm_UpperTheory_ConvolutionTheory_L1_typedEx
-- name    : UpperTheory.ConvolutionTheory.L1.typedEx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:07:58.094163+00:00
-- url     : https://prove2.me/theorems/b7fb31df-71a3-58db-9e0a-e3a70269fc75
-- title:
--   L1: typed Ex
-- statement:
--   The L1 construction uses the typed Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TypedEx.lean#L301-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TypedEx.lean#L301-L344

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Definitions.hex_30.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TypedEx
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

theorem UpperTheory.ConvolutionTheory.L1.typedEx :
    UpperTheory.ConvolutionTheory.L1.TypedEx := by sorry
