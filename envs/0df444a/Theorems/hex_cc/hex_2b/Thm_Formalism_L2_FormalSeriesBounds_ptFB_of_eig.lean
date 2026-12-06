-- Prove2me | Theorems.hex_cc.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_eig
-- name    : Formalism.L2.FormalSeriesBounds.ptFB_of_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:37:26.711342+00:00
-- url     : https://prove2.me/theorems/cc2baa2e-cdee-513b-94e6-220fcd77434d
-- title:
--   Formal Series Bounds: pt FB of eig
-- statement:
--   The Formal Series Bounds construction uses the pt FB of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTEig.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTEig.lean#L7-L10

import Definitions.hex_da.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfClose
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Definitions.hex_76.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_ProjFBOfEig
import Definitions.hex_34.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.ptFB_of_eig (hE : RowTiePKey.KeyEigSt) : PTFBSt := by sorry
