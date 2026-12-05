-- Prove2me | Theorems.hex_90.hex_2a.Thm_HeightCancellation_stSing
-- name    : HeightCancellation.stSing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:14.715557+00:00
-- url     : https://prove2.me/theorems/902af1b2-b312-53ab-8fdf-153890587094
-- title:
--   Height Cancellation: st Sing
-- statement:
--   The Height Cancellation construction uses the st Sing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/StSing.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/StSing.lean#L8-L9

import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Definitions.hex_df.hex_1f.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ValDetFac
import Definitions.hex_37.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsValueAtValAtOfRegAt
import Definitions.hex_a0.hex_64.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
import Definitions.hex_53.hex_8c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SameOrbitTrans
import Definitions.hex_a7.hex_9e.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_StSing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem HeightCancellation.stSing : SquareStatements.StSing := by sorry
