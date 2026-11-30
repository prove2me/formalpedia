-- Prove2me | Theorems.hex_6f.hex_66.Thm_Formalism_MainNotions_Ext_endIntW_of
-- name    : Formalism.MainNotions.Ext.endIntW_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:24:49.812172+00:00
-- url     : https://prove2.me/theorems/6f66a1db-130f-5c90-88d8-7df1d54d06dc
-- title:
--   Ext: end Int W of
-- statement:
--   The Ext construction uses the end Int W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/EndIntWOf.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/EndIntWOf.lean#L23-L29

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext

theorem Formalism.MainNotions.Ext.endIntW_of (H : EndIntWG) (D : D7) (hO : okpInert D) : StatementEndomorphismIntegralWitt D := by sorry
