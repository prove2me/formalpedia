-- Prove2me | Theorems.hex_d2.hex_32.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_projFB_of_eig
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.projFB_of_eig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:32:57.320131+00:00
-- url     : https://prove2.me/theorems/d232705d-50d7-4879-bde6-fd3fa9758f2d
-- title:
--   Row Tie PKey: proj FB of eig
-- statement:
--   The Row Tie PKey construction uses the proj FB of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ProjFBOfEig.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ProjFBOfEig.lean#L8-L8

import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTop
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
import Definitions.hex_76.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_ProjFBOfEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.projFB_of_eig (hE : KeyEigSt) : ProjFBSt := by sorry
