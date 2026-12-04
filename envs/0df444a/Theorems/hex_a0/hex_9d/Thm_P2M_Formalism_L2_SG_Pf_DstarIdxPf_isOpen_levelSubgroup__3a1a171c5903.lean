-- Prove2me | Theorems.hex_a0.hex_9d.Thm_P2M_Formalism_L2_SG_Pf_DstarIdxPf_isOpen_levelSubgroup__3a1a171c5903
-- name    : P2M_Formalism_L2_SG_Pf_DstarIdxPf_isOpen_levelSubgroup__3a1a171c5903
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:11.759497+00:00
-- url     : https://prove2.me/theorems/a09d0f95-e127-527d-b9bf-d4f11a71bd26
-- title:
--   P2 M Formalism L2 SG Pf Dstar Idx Pf is Open level Subgroup  3a1a171c5903: P2 M Formalism L2 SG Pf Dstar Idx Pf is Open level Subgroup  3a1a171c5903
-- statement:
--   The P2 M Formalism L2 SG Pf Dstar Idx Pf is Open level Subgroup  3a1a171c5903 construction uses the P2 M Formalism L2 SG Pf Dstar Idx Pf is Open level Subgroup  3a1a171c5903 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DstarIdxPf.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DstarIdxPf.lean#L43-L47

import Mathlib
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DstarIdxPf
open MeasureTheory Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets PI.MassDataKppVolLemmas
open scoped ENNReal
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)

theorem P2M_Formalism_L2_SG_Pf_DstarIdxPf_isOpen_levelSubgroup__3a1a171c5903 : IsOpen ((levelSubgroupOfCharacter X (Formalism.L2.SG.Closed.level_subgroup_is_group X) : Subgroup X.B.I.Gf) : Set X.B.I.Gf) := by sorry

alias «Formalism».«L2».«SG».«Pf».«DstarIdxPf».«isOpen_levelSubgroup'» := P2M_Formalism_L2_SG_Pf_DstarIdxPf_isOpen_levelSubgroup__3a1a171c5903
