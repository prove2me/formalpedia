-- Prove2me | Theorems.hex_7e.hex_23.Thm_Formalism_MainNotions_Ext_stmt_endIntW_of_okp
-- name    : Formalism.MainNotions.Ext.stmt_endIntW_of_okp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:20:09.98916+00:00
-- url     : https://prove2.me/theorems/7e233015-c814-5155-838e-b3561903f016
-- title:
--   Ext: stmt end Int W of okp
-- statement:
--   The Ext construction uses the stmt end Int W of okp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/StmtEndIntWOfOkp.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/StmtEndIntWOfOkp.lean#L21-L22

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_70.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfSubst
import Definitions.hex_9a.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfRing
import Mathlib
import Definitions.hex_ea.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EvenPowerSeries_WqEven
import Definitions.hex_85.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittLogarithm
import Definitions.hex_62.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittFrobeniusEnd
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext

theorem Formalism.MainNotions.Ext.stmt_endIntW_of_okp (D : Formalism.BasicNotions.D7) (hO : Formalism.MainNotions.GL3Theta.okpInert D) : Formalism.MainNotions.GL3Theta.StatementEndomorphismIntegralWitt D := by sorry
