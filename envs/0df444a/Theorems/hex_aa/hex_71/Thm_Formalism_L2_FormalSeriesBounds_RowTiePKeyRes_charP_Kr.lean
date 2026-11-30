-- Prove2me | Theorems.hex_aa.hex_71.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_charP_Kr
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.charP_Kr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:39:11.732519+00:00
-- url     : https://prove2.me/theorems/aa713dae-f3d1-5382-974a-d8960a30e2eb
-- title:
--   Row Tie PKey Res: char P Kr
-- statement:
--   The Row Tie PKey Res construction uses the char P Kr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyRes2.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyRes2.lean#L79-L87

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
variable {C : Type} [Field C] (V : VF C)

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.charP_Kr : CharP (Kr V) V.l := by sorry
