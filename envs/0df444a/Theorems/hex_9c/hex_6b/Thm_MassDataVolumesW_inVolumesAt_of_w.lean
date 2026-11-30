-- Prove2me | Theorems.hex_9c.hex_6b.Thm_MassDataVolumesW_inVolumesAt_of_w
-- name    : MassDataVolumesW.inVolumesAt_of_w
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:08.758368+00:00
-- url     : https://prove2.me/theorems/9c6b6812-7ac0-5ca2-a82c-6c0a81e6f93e
-- title:
--   Mass Data Volumes W: in Volumes At of w
-- statement:
--   The Mass Data Volumes W construction uses the in Volumes At of w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/InVolumesAtOfSWW.lean#L65-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/InVolumesAtOfSWW.lean#L65-L87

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

theorem MassDataVolumesW.inVolumesAt_of_w
    (hV : ∀ {D : D7} (X : HidaSetting D),
      Formalism.L2.SG.Pf.NcWeil.VolStabW X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J)
    (hG : StepGramH) :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
      (L : LocIn (TypX X)) (A : AnIn), InVolumesAt X hb hK FdN FdN' u u' X0 L A := by sorry
