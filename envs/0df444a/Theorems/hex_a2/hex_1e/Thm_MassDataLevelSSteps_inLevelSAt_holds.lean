-- Prove2me | Theorems.hex_a2.hex_1e.Thm_MassDataLevelSSteps_inLevelSAt_holds
-- name    : MassDataLevelSSteps.inLevelSAt_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:12:43.469976+00:00
-- url     : https://prove2.me/theorems/a21e8332-2bca-594a-a932-0a05d404d533
-- title:
--   Mass Data Level SSteps: in Level SAt holds
-- statement:
--   The Mass Data Level SSteps construction uses the in Level SAt holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/Assembly.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/Assembly.lean#L23-L29

import Mathlib
import Definitions.hex_d0.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_InLevelSAtOfParts
import Definitions.hex_50.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_KSpTop
import Definitions.hex_64.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_CMInst
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
import Definitions.hex_bd.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ProdNH
import Definitions.hex_b3.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobFromParts
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
import Definitions.hex_d4.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_PsiVMulVec
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_25.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.L2.SG.TypedSets Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge

theorem MassDataLevelSSteps.inLevelSAt_holds :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
      (L : LocIn (TypX X)) (A : AnIn), InLevelSAt X hb hK FdN FdN' u u' X0 L A := by sorry
