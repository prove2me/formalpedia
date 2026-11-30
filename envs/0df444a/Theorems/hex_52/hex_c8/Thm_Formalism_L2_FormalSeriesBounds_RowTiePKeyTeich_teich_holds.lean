-- Prove2me | Theorems.hex_52.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyTeich_teich_holds
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.teich_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:32.782721+00:00
-- url     : https://prove2.me/theorems/52c89637-b4f8-54bd-b6ab-913cb5b4c4e8
-- title:
--   Row Tie PKey Teich: teich holds
-- statement:
--   The Row Tie PKey Teich construction uses the teich holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTeich2.lean#L188-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTeich2.lean#L188-L327

import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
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
open Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
open RowTiePKey RowTiePE0

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.teich_holds : TeichSt := by sorry
