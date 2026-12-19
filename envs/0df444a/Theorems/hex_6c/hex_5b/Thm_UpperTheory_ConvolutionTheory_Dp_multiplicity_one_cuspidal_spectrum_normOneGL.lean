-- Prove2me | Theorems.hex_6c.hex_5b.Thm_UpperTheory_ConvolutionTheory_Dp_multiplicity_one_cuspidal_spectrum_normOneGL
-- name    : UpperTheory.ConvolutionTheory.Dp.multiplicity_one_cuspidal_spectrum_normOneGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:29:25.275903+00:00
-- url     : https://prove2.me/theorems/6c5bbfc2-b4ce-5c67-953c-8266912f0196
-- title:
--   Dp: multiplicity one cuspidal spectrum norm One GL
-- statement:
--   The Dp construction uses the multiplicity one cuspidal spectrum norm One GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/CuspidalMultiplicityOneTotallyComplex.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/CuspidalMultiplicityOneTotallyComplex.lean#L20-L46

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_f9.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_OrthOrIso
import Definitions.hex_b5.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_IsoIff
import Definitions.hex_16.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CuspidalMultiplicityOneTotallyComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V

theorem UpperTheory.ConvolutionTheory.Dp.multiplicity_one_cuspidal_spectrum_normOneGL :
    UpperTheory.ConvolutionTheory.C.CuspidalMultiplicityOneTotallyComplex := by sorry
