-- Prove2me | Theorems.hex_cc.hex_b5.Thm_Formalism_L2_FormalSeriesBounds_ptExSelf_of_pt
-- name    : Formalism.L2.FormalSeriesBounds.ptExSelf_of_pt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:30:33.265922+00:00
-- url     : https://prove2.me/theorems/ccb5f5da-b6c4-5b5d-903c-68a89840c65a
-- title:
--   Formal Series Bounds: pt Ex Self of pt
-- statement:
--   The Formal Series Bounds construction uses the pt Ex Self of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelf.lean#L211-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTSelf.lean#L211-L214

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

theorem Formalism.L2.FormalSeriesBounds.ptExSelf_of_pt (h : PTSelfSt) : PTExSelfSt := by sorry
