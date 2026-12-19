-- Prove2me | Theorems.hex_d0.hex_74.Thm_UpperTheory_ConvolutionTheory_GM_sphAct
-- name    : UpperTheory.ConvolutionTheory.GM.sphAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:02:13.600209+00:00
-- url     : https://prove2.me/theorems/d074d579-d010-5892-ad60-9d93ee27ad46
-- title:
--   GM: sph Act
-- statement:
--   The GM construction uses the sph Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/SphAct.lean#L327-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/SphAct.lean#L327-L339

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_41.hex_24.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_SphAct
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
noncomputable section
open GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.HeckeAlgebra.HeckeAlgebraLevel Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel

theorem UpperTheory.ConvolutionTheory.GM.sphAct :
    SphAct := by sorry
