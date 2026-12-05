-- Prove2me | Theorems.hex_76.hex_05.Thm_Formalism_L2_FormalSeriesBounds_ptSelf_of_lieSelf
-- name    : Formalism.L2.FormalSeriesBounds.ptSelf_of_lieSelf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:30:30.206424+00:00
-- url     : https://prove2.me/theorems/76054124-e620-5886-899d-4d83c78db835
-- title:
--   Formal Series Bounds: pt Self of lie Self
-- statement:
--   The Formal Series Bounds construction uses the pt Self of lie Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelfClose.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelfClose.lean#L6-L6

import Definitions.hex_bc.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTClose
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_da.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.ptSelf_of_lieSelf (h : ProjLieSelfSt) : PTSelfSt := by sorry
