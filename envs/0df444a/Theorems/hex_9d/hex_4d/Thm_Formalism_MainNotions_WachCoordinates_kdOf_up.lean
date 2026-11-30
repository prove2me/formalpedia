-- Prove2me | Theorems.hex_9d.hex_4d.Thm_Formalism_MainNotions_WachCoordinates_kdOf_up
-- name    : Formalism.MainNotions.WachCoordinates.kdOf_up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:10:26.358431+00:00
-- url     : https://prove2.me/theorems/9d4d6fe5-58de-5b4c-a451-e4893ad75e5c
-- title:
--   Wach Coordinates: kd Of up
-- statement:
--   The Wach Coordinates construction uses the kd Of up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L22-L26

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)

theorem Formalism.MainNotions.WachCoordinates.kdOf_up {n : ℕ} {ty : ZMod n → LT} {i : ZMod n} (h : kdOf ty i = Kind.up) :
    ty i = LT.up (bbOf ty i) := by sorry
