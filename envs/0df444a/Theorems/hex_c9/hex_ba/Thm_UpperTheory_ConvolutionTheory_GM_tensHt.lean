-- Prove2me | Theorems.hex_c9.hex_ba.Thm_UpperTheory_ConvolutionTheory_GM_tensHt
-- name    : UpperTheory.ConvolutionTheory.GM.tensHt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:50:28.886657+00:00
-- url     : https://prove2.me/theorems/c9ba3223-85b4-5d60-9b60-11a840dfda0d
-- title:
--   GM: tens Ht
-- statement:
--   The GM construction uses the tens Ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/TensHt.lean#L103-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/TensHt.lean#L103-L209

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_b7.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicNormDetLeHeightPow
import Definitions.hex_31.hex_cf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalHeightDeterminant
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_TensHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM

theorem UpperTheory.ConvolutionTheory.GM.tensHt : TensHt := by sorry
