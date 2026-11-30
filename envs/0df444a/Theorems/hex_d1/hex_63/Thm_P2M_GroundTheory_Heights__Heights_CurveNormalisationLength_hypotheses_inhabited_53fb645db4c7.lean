-- Prove2me | Theorems.hex_d1.hex_63.Thm_P2M_GroundTheory_Heights__Heights_CurveNormalisationLength_hypotheses_inhabited_53fb645db4c7
-- name    : P2M_GroundTheory_Heights__Heights_CurveNormalisationLength_hypotheses_inhabited_53fb645db4c7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:14:17.948091+00:00
-- url     : https://prove2.me/theorems/d163d9a0-3c13-5e3d-848a-3b5c81b65527
-- title:
--   P2 M Ground Theory Heights  Heights Curve Normalisation Length hypotheses inhabited 53fb645db4c7: P2 M Ground Theory Heights  Heights Curve Normalisation Length hypotheses inhabited 53fb645db4c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Curve Normalisation Length hypotheses inhabited 53fb645db4c7 construction uses the P2 M Ground Theory Heights  Heights Curve Normalisation Length hypotheses inhabited 53fb645db4c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StCurveNormalisationLength.lean#L102-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StCurveNormalisationLength.lean#L102-L119

import Mathlib
import Definitions.hex_d6.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceObjects
import Definitions.hex_04.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveNormalisationLength
import Theorems.hex_de.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBaseChange_hypotheses_inhabited_d4e9bb785044
import Theorems.hex_01.hex_26.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSectionVertical_hypotheses_inhabited_25f0794614ab
import Theorems.hex_e1.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_hypotheses_inhabited_b7e6b352f62b
import Theorems.hex_83.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSwap_hypotheses_inhabited_286c010aa601
import Theorems.hex_08.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_hypotheses_inhabited_32f5e648d58c
import Theorems.hex_dd.hex_30.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightMul_hypotheses_inhabited_0cc03fe7f1d0
import Theorems.hex_94.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecursion_hypotheses_inhabited_a59b12a05d49
import Theorems.hex_6c.hex_58.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_BadSetSmaller_hypotheses_inhabited_518179c23e1e
import Theorems.hex_2b.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_ConeScaling_hypotheses_inhabited_3ec3ee98400d
import Theorems.hex_ab.hex_70.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_DiscriminantCover_hypotheses_inhabited_2644c95f15d5
import Theorems.hex_75.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_hypotheses_inhabited_1fd1f8474422
import Theorems.hex_f3.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_GenericProjectionFinite_hypotheses_inhabited_686ed1fbed83
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_hypotheses_inhabited_a1fb323fc42c
import Theorems.hex_ab.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_ConeToProjective_hypotheses_inhabited_7abb49e6f60d
import Theorems.hex_7d.hex_60.Thm_P2M_GroundTheory_Heights__Heights_CutOff_hypotheses_inhabited_9186512a8ff8
import Theorems.hex_0c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_GreenSymmetry_hypotheses_inhabited_2fbf7471ddd6
import Theorems.hex_03.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IntegralIndep_hypotheses_inhabited_7f5e28d108f0
import Theorems.hex_a5.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LocalOrder_hypotheses_inhabited_8620e7bf033a
import Theorems.hex_c9.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LogIntegrable_hypotheses_inhabited_11aa156c64d9
import Theorems.hex_15.hex_33.Thm_P2M_GroundTheory_Heights__Heights_MahlerMul_hypotheses_inhabited_95e2ae5d82a5
import Theorems.hex_2a.hex_06.Thm_P2M_GroundTheory_Heights__Heights_MahlerSection_hypotheses_inhabited_066629c10381
import Theorems.hex_1a.hex_16.Thm_P2M_GroundTheory_Heights__Heights_PoincareLelong_hypotheses_inhabited_053257e28e97
import Theorems.hex_b9.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_SphereMeanLinear_hypotheses_inhabited_1fdf021d66be
import Theorems.hex_87.hex_87.Thm_P2M_GroundTheory_Heights__Heights_StokesOnVariety_hypotheses_inhabited_33c8d7325eaa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ComplexSets
noncomputable section
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_CurveNormalisationLength_hypotheses_inhabited_53fb645db4c7 :
    IsRadicalAt (⊥ : Ideal (MvPolynomial (Fin 1) ℂ)) 0 ∧
      ringKrullDim (curveLocalRing (⊥ : Ideal (MvPolynomial (Fin 1) ℂ)) 0) = 1 ∧
      algebraMap (MvPolynomial (Fin 1) ℂ) (curveLocalRing (⊥ : Ideal (MvPolynomial (Fin 1) ℂ)) 0) (X 0) ∈
        nonZeroDivisors (curveLocalRing (⊥ : Ideal (MvPolynomial (Fin 1) ℂ)) 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CurveNormalisationLength».«hypotheses_inhabited» := P2M_GroundTheory_Heights__Heights_CurveNormalisationLength_hypotheses_inhabited_53fb645db4c7
