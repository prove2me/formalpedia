-- Prove2me | Theorems.hex_6b.hex_05.Thm_Formalism_MainNotions_GapDS_thrDS_le
-- name    : Formalism.MainNotions.GapDS.thrDS_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:53:32.014608+00:00
-- url     : https://prove2.me/theorems/6b057a7a-f984-4f2c-bc53-161f95b736dd
-- title:
--   Gap DS: thr DS le
-- statement:
--   The Gap DS construction uses the thr DS le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeGapDS.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeGapDS.lean#L19-L28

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

theorem Formalism.MainNotions.GapDS.thrDS_le {n : ℕ} (ε : Fin n → Bool) : thrDS ε ≤ (n : ℝ) ^ 3 + 1 := by sorry
