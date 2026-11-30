-- Prove2me | Theorems.hex_85.hex_67.Thm_Formalism_MainNotions_GapDS_pOf_le
-- name    : Formalism.MainNotions.GapDS.pOf_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:51.744597+00:00
-- url     : https://prove2.me/theorems/85674294-fb6f-5e84-893e-a461283f4a7b
-- title:
--   Gap DS: p Of le
-- statement:
--   The Gap DS construction uses the p Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeGapDS.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeGapDS.lean#L11-L13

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

theorem Formalism.MainNotions.GapDS.pOf_le {n : ℕ} (ε : Fin n → Bool) : pOf ε ≤ n := by sorry
