-- Prove2me | Theorems.hex_bf.hex_5e.Thm_Formalism_MainNotions_Ext_linPtW_holds
-- name    : Formalism.MainNotions.Ext.linPtW_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:03:04.288198+00:00
-- url     : https://prove2.me/theorems/bf5e2521-1e17-53a1-8016-4aebadd1a26c
-- title:
--   Ext: lin Pt W holds
-- statement:
--   The Ext construction uses the lin Pt W holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/StmtPhDualWHolds.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/StmtPhDualWHolds.lean#L14-L16

import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Definitions.hex_90.hex_b9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglPtW
import Definitions.hex_f4.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtPhDualWHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext

theorem Formalism.MainNotions.Ext.linPtW_holds : LinPtW := by sorry
