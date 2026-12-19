-- Prove2me | Theorems.hex_7d.hex_f2.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_trAdm_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.trAdm_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:15:50.925688+00:00
-- url     : https://prove2.me/theorems/7df2a5d4-02e6-5522-8d4e-79c7fc442932
-- title:
--   Rank Two Descent: tr Adm of
-- statement:
--   The Rank Two Descent construction uses the tr Adm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/AdmissibleRightTranslate.lean#L232-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/AdmissibleRightTranslate.lean#L232-L238

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerPeriodAddSmulAndNormLe
import Definitions.hex_72.hex_a4.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsBoundCuspFormOfUnitaryCentralCharacter
import Definitions.hex_bf.hex_3a.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralUnipotentCoordinatesEqZeroOfCuspidal
import Definitions.hex_88.hex_34.Def_Development_AutomorphicArithmetic_WhittakerHecke_ArchimedeanConjugateCurveOneParameterSubgroup
import Definitions.hex_49.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffLieDerivUnipotentEqMul
import Definitions.hex_94.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffNeZeroFiniteAdeleMemCompact
import Definitions.hex_49.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_AdmissibleRightTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.trAdm_of :
    DecE → TrAdm := by sorry
