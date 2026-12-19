-- Prove2me | Theorems.hex_87.hex_75.Thm_GlobalTheory_NGRowClose_rowNGP_of_formNGVanish
-- name    : GlobalTheory.NGRowClose.rowNGP_of_formNGVanish
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:48:48.454872+00:00
-- url     : https://prove2.me/theorems/87759377-240d-5dd9-a406-a069dc632537
-- title:
--   NGRow Close: row NGP of form NGVanish
-- statement:
--   The NGRow Close construction uses the row NGP of form NGVanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CorankOneNonGenericRowBoundClosed.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CorankOneNonGenericRowBoundClosed.lean#L21-L26

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_5e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOnePairsNonGenericRowBoundOfRemainingPremiStatement
import Definitions.hex_fe.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NongenericRowStatementsOfFamilyStatementsStatement
import Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyRowWeightSumUnfoldingIdentityProofStatement
import Definitions.hex_69.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyGenericMassPositiveBoundedProofStatement
import Definitions.hex_2d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyGroupSumFactorsRowWeightAmplitudeProofStatement
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyLocalObjectsExistAtTermsProofStatement
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOneTermsFamilyCutByDefectStatement
import Definitions.hex_50.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneNonGenericRowBoundClosed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
open GlobalTheory GlobalTheory.NGRowClose

theorem GlobalTheory.NGRowClose.rowNGP_of_formNGVanish (hSW : PI.VolStabS.MassDataS.SWXS) (hC : StepChoiceConstantsC)
    (hP : StepPinExists) (hF : Formalism.L2.SG.NGVanish.FormNGC) (hB : StepThmBPinnedP) :
    RowNGP := by sorry
