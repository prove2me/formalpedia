-- Prove2me | Theorems.hex_54.hex_6d.Thm_GlobalTheory_GenMassBound_zhat_isom
-- name    : GlobalTheory.GenMassBound.zhat_isom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:30.180462+00:00
-- url     : https://prove2.me/theorems/546dd821-dc9b-57de-8804-f999338293b0
-- title:
--   Gen Mass Bound: zhat isom
-- statement:
--   The Gen Mass Bound construction uses the zhat isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericMassLeHeightPowMulGluedCount.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericMassLeHeightPowMulGluedCount.lean#L57-L63

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassPairingClassBounds
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOntoStatement
import Definitions.hex_68.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipotStatement
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClassesStatement
import Definitions.hex_54.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedCountGluedLatticesEqMassMulLocalStatement
import Definitions.hex_4d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassClassEqWeightCountStatement
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFramesStatement
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Definitions.hex_a8.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalPairingClassStableUnitriangularChangeStatement
import Definitions.hex_63.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairValueInvariantUnitriangularChangeStatement
import Definitions.hex_83.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericMassLeHeightPowMulGluedCount
import Theorems.hex_f7.hex_84.Thm_GlobalTheory_FrameAct_isom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt Formalism.L2.SG.NGData Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GenMassBound

theorem GlobalTheory.GenMassBound.zhat_isom : ∀ (D : D7) {T T' : D.host.E} (F G : LFlag (VS D) D.R.rS T) (F' G' : LFlag (VS D) D.R.rS T') (m : GV D), m ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → (∀ a, frame G a = m (frame F a)) → (∀ a, frame G' a = m (frame F' a)) → ZhatL G G' = ZhatL F F' := by sorry
