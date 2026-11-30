-- Prove2me | Theorems.hex_74.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyDelta_holds
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.keyDelta_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:09.088712+00:00
-- url     : https://prove2.me/theorems/74e9b4ff-69e4-5e53-873b-ee0539361dad
-- title:
--   Row Tie PKey: key Delta holds
-- statement:
--   The Row Tie PKey construction uses the key Delta holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L164-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L164-L273

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.keyDelta_holds : KeyDeltaSt := by sorry
