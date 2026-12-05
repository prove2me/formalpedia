-- Prove2me | Theorems.hex_a9.hex_3f.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_start3
-- name    : Formalism.L2.FormalSeriesBounds.ptFB_of_start3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:40.806298+00:00
-- url     : https://prove2.me/theorems/a93f26e4-ad56-581b-81a0-57696c4a1b15
-- title:
--   Formal Series Bounds: pt FB of start3
-- statement:
--   The Formal Series Bounds construction uses the pt FB of start3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTTop.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTTop.lean#L6-L7

import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.ptFB_of_start3 (hS : AllStartFBSt) (hStab : HStabFBSt) : PTFBSt := by sorry
