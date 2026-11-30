-- Prove2me | Theorems.hex_5e.hex_76.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyEig_holds
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.keyEig_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:23:36.60611+00:00
-- url     : https://prove2.me/theorems/5e765ba4-b255-5dde-9659-74245b811a96
-- title:
--   Row Tie PKey: key Eig holds
-- statement:
--   The Row Tie PKey construction uses the key Eig holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEig2.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEig2.lean#L9-L9

import Definitions.hex_25.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigD
import Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
import Definitions.hex_25.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyJoint
import Definitions.hex_41.hex_04.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEig2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.keyEig_holds : KeyEigSt := by sorry
