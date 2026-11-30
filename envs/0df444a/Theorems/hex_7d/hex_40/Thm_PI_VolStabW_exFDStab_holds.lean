-- Prove2me | Theorems.hex_7d.hex_40.Thm_PI_VolStabW_exFDStab_holds
-- name    : PI.VolStabW.exFDStab_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:44:49.382847+00:00
-- url     : https://prove2.me/theorems/7d40ab1f-db25-46ed-a77a-b3ae57e13a39
-- title:
--   Vol Stab W: ex FDStab holds
-- statement:
--   The Vol Stab W construction uses the ex FDStab holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/ExFDStabFin.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/ExFDStabFin.lean#L12-L12

import Mathlib
import Definitions.hex_fe.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_ExFDStab
import Definitions.hex_30.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoClose
import Definitions.hex_6f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_EqZeroOfMemNbhdA
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_06.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_ExFDStabFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabW

theorem PI.VolStabW.exFDStab_holds : ExFDStab := by sorry
