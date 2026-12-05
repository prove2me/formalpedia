-- Prove2me | Theorems.hex_cb.hex_32.Thm_Formalism_L2_FormalSeriesBounds_ptSelf_of_start
-- name    : Formalism.L2.FormalSeriesBounds.ptSelf_of_start
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:13:25.65401+00:00
-- url     : https://prove2.me/theorems/cb327eb4-0017-54e4-b442-542497a2ea11
-- title:
--   Formal Series Bounds: pt Self of start
-- statement:
--   The Formal Series Bounds construction uses the pt Self of start property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelfEx.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelfEx.lean#L49-L50

import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Definitions.hex_c8.hex_78.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimSelf
import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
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

theorem Formalism.L2.FormalSeriesBounds.ptSelf_of_start (hS : AllStartSelfSt) (hAct : OActSelfSt) (hStab : HStabSelfSt) : PTSelfSt := by sorry
