-- Prove2me | Theorems.hex_64.hex_df.Thm_MassDataVolumesW_stepSizeW
-- name    : MassDataVolumesW.stepSizeW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:36.878478+00:00
-- url     : https://prove2.me/theorems/64df2a71-174a-52b8-af75-83d9675a0cd5
-- title:
--   Mass Data Volumes W: step Size W
-- statement:
--   The Mass Data Volumes W construction uses the step Size W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/InVolumesAtOfSWW.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/InVolumesAtOfSWW.lean#L53-L59

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_46.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcWeil
import Definitions.hex_f1.hex_52.Def_Formalism_PeriodIntegrals_VolFromSW
import Definitions.hex_c8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_Assembly
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_76.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepFrameStd
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_4d.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_InVolumesAtOfSWW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataVolumesW
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Volumes
  Formalism.L2.SG.Measures Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MeasureTheory
open scoped TensorProduct

theorem MassDataVolumesW.stepSizeW : ∀ {D : D7} (X : HidaSetting D), 4 * D.R.rS + 5 ≤ X.B.I.n := by sorry
