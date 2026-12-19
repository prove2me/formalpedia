-- Prove2me | Theorems.hex_58.hex_97.Thm_UpperTheory_ConvolutionTheory_GM_uiwFin
-- name    : UpperTheory.ConvolutionTheory.GM.uiwFin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:57:20.398165+00:00
-- url     : https://prove2.me/theorems/5897fe8f-437f-5322-94ac-7401a1970029
-- title:
--   GM: uiw Fin
-- statement:
--   The GM construction uses the uiw Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/UiwFin.lean#L112-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/UiwFin.lean#L112-L133

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_03.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_StepFin
import Definitions.hex_55.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_UiwMul
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_8b.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
import Definitions.hex_8a.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_UiwFin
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

theorem UpperTheory.ConvolutionTheory.GM.uiwFin :
    UiwFin := by sorry
