-- Prove2me | Theorems.hex_4e.hex_e0.Thm_Formalism_L2_FormalSeriesBounds_cartFB_of_proj
-- name    : Formalism.L2.FormalSeriesBounds.cartFB_of_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:10:02.139115+00:00
-- url     : https://prove2.me/theorems/4ee0f956-c628-597e-bc40-8b45e141b094
-- title:
--   Formal Series Bounds: cart FB of proj
-- statement:
--   The Formal Series Bounds construction uses the cart FB of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTFinal.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTFinal.lean#L15-L16

import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_fa.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFBTop
import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.cartFB_of_proj (hP : ProjFBSt) (hStab : HStabFBSt) : CartFBSt := by sorry
