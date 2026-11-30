-- Prove2me | Theorems.hex_69.hex_87.Thm_PI_VolStabS_exFDStab_holds
-- name    : PI.VolStabS.exFDStab_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:45:27.591052+00:00
-- url     : https://prove2.me/theorems/6987d2d3-48eb-5f58-96ae-fbf7cdbc4a36
-- title:
--   Vol Stab S: ex FDStab holds
-- statement:
--   The Vol Stab S construction uses the ex FDStab holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExFDStabFin.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExFDStabFin.lean#L12-L12

import Mathlib
import Definitions.hex_64.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStab
import Definitions.hex_52.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoClose
import Definitions.hex_6f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_EqZeroOfMemNbhdA
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_c5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStabFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS

theorem PI.VolStabS.exFDStab_holds : ExFDStab := by sorry
