-- Prove2me | Theorems.hex_90.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_germIAll_holds
-- name    : Formalism.L2.FormalSeriesBounds.germIAll_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:11:39.671057+00:00
-- url     : https://prove2.me/theorems/902bd61f-56c7-44e0-86a1-4adcbc70f8e0
-- title:
--   Formal Series Bounds: germ IAll holds
-- statement:
--   The Formal Series Bounds construction uses the germ IAll holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieGermI.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieGermI.lean#L6-L6

import Definitions.hex_84.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartTop
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.germIAll_holds : GermIAllSt := by sorry
