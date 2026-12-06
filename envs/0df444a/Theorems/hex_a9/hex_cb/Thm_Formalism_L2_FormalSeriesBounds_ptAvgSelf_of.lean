-- Prove2me | Theorems.hex_a9.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_ptAvgSelf_of
-- name    : Formalism.L2.FormalSeriesBounds.ptAvgSelf_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:15:03.019532+00:00
-- url     : https://prove2.me/theorems/a9cbfd8f-664c-5b74-95fb-1f3fc6124acb
-- title:
--   Formal Series Bounds: pt Avg Self of
-- statement:
--   The Formal Series Bounds construction uses the pt Avg Self of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelf.lean#L179-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelf.lean#L179-L206

import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds

theorem Formalism.L2.FormalSeriesBounds.ptAvgSelf_of (hAct : OActSelfSt) (hLim : LimSelfSt) : PTAvgSelfSt := by sorry
