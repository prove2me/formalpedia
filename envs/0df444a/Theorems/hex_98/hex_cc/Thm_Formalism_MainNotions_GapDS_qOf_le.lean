-- Prove2me | Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_GapDS_qOf_le
-- name    : Formalism.MainNotions.GapDS.qOf_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:58:55.044244+00:00
-- url     : https://prove2.me/theorems/98ccd780-921a-527e-b98d-fd16b6ea3bb8
-- title:
--   Gap DS: q Of le
-- statement:
--   The Gap DS construction uses the q Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeGapDS.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeGapDS.lean#L15-L17

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GapDS
open Formalism.MainNotions.PlaceDegreeData

theorem Formalism.MainNotions.GapDS.qOf_le {n : ℕ} (ε : Fin n → Bool) : qOf ε ≤ n := by sorry
