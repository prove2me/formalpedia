-- Prove2me | Theorems.hex_9d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_SliceFormMass_proof_ca028ebcf59b
-- name    : P2M_GroundTheory_Heights__Heights_SliceFormMass_proof_ca028ebcf59b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:48.021133+00:00
-- url     : https://prove2.me/theorems/9d5aaab9-4b78-5418-9acb-aad9011bc1d9
-- title:
--   P2 M Ground Theory Heights  Heights Slice Form Mass proof ca028ebcf59b: P2 M Ground Theory Heights  Heights Slice Form Mass proof ca028ebcf59b
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Form Mass proof ca028ebcf59b construction uses the P2 M Ground Theory Heights  Heights Slice Form Mass proof ca028ebcf59b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormMass.lean#L46-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormMass.lean#L46-L83

import Mathlib
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_2c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormMass
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1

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
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_SliceFormMass_proof_ca028ebcf59b (hI : SliceIdeal.Statement) (hM : SliceMassFinite.Statement)
    (hC : SheetFormCompare.Statement) : SliceFormMass.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceFormMass».«proof» := P2M_GroundTheory_Heights__Heights_SliceFormMass_proof_ca028ebcf59b
