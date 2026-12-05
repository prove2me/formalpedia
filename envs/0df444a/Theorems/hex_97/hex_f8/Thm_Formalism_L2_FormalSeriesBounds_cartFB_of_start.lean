-- Prove2me | Theorems.hex_97.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_cartFB_of_start
-- name    : Formalism.L2.FormalSeriesBounds.cartFB_of_start
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:25.745342+00:00
-- url     : https://prove2.me/theorems/97f89279-4160-54cb-8d62-9089cdf40fee
-- title:
--   Formal Series Bounds: cart FB of start
-- statement:
--   The Formal Series Bounds construction uses the cart FB of start property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTTop.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTTop.lean#L9-L10

import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.cartFB_of_start (hS : AllStartFBSt) (hStab : HStabFBSt) : CartFBSt := by sorry
