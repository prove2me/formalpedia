-- Prove2me | Theorems.hex_91.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_ptSelf_holds
-- name    : Formalism.L2.FormalSeriesBounds.ptSelf_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:56:13.903153+00:00
-- url     : https://prove2.me/theorems/91c42516-6f35-521a-a82c-7c328367cf07
-- title:
--   Formal Series Bounds: pt Self holds
-- statement:
--   The Formal Series Bounds construction uses the pt Self holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTDone.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTDone.lean#L6-L6

import Definitions.hex_34.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEig
import Definitions.hex_41.hex_04.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEig2
import Definitions.hex_a0.hex_b7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.ptSelf_holds : PTSelfSt := by sorry
