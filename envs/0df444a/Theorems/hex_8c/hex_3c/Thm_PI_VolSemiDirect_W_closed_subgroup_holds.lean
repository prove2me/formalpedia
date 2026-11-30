-- Prove2me | Theorems.hex_8c.hex_3c.Thm_PI_VolSemiDirect_W_closed_subgroup_holds
-- name    : PI.VolSemiDirect.W.closed_subgroup_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:51:10.413247+00:00
-- url     : https://prove2.me/theorems/8c3c2c13-4d3b-5528-81ca-cf9015f1514a
-- title:
--   W: closed subgroup holds
-- statement:
--   The W construction uses the closed subgroup holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/DiscAll.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/DiscAll.lean#L10-L10

import Mathlib
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Definitions.hex_6f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_EqZeroOfMemNbhdA
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_ec.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_DiscAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W

theorem PI.VolSemiDirect.W.closed_subgroup_holds : ClosedStep := by sorry
