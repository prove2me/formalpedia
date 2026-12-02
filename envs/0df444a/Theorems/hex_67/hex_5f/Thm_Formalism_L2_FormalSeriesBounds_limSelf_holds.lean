-- Prove2me | Theorems.hex_67.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_limSelf_holds
-- name    : Formalism.L2.FormalSeriesBounds.limSelf_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:52:49.67382+00:00
-- url     : https://prove2.me/theorems/675f6543-dd53-56ff-99da-a5b5e81ea9f4
-- title:
--   Formal Series Bounds: lim Self holds
-- statement:
--   The Formal Series Bounds construction uses the lim Self holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLimSelf.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLimSelf.lean#L9-L17

import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_c8.hex_78.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimSelf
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

theorem Formalism.L2.FormalSeriesBounds.limSelf_holds : LimSelfSt := by sorry
