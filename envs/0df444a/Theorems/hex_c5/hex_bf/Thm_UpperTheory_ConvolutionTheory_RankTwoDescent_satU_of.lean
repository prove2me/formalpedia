-- Prove2me | Theorems.hex_c5.hex_bf.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_satU_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.satU_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:04:51.681605+00:00
-- url     : https://prove2.me/theorems/c5bf079c-3b00-5980-b03c-24024a37d29b
-- title:
--   Rank Two Descent: sat U of
-- statement:
--   The Rank Two Descent construction uses the sat U of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/CardHeckeT1Cosets.lean#L204-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/CardHeckeT1Cosets.lean#L204-L230

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_b9.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatHerm
import Definitions.hex_7a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitarisableOfIsLocCompCusp
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTjCosetsFiniteCardLe
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeEigenvalueLeCardCosetsStatement
import Definitions.hex_d2.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_CardHeckeT1Cosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.ResW GlobalTheory.LFun Formalism.L2.Host
open UpperTheory.ConvolutionTheory.RankTwoDescent

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.satU_of :
    SatU := by sorry
