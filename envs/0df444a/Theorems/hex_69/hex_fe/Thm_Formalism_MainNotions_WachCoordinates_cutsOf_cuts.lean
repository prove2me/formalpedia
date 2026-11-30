-- Prove2me | Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
-- name    : Formalism.MainNotions.WachCoordinates.cutsOf_cuts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:24:15.28813+00:00
-- url     : https://prove2.me/theorems/69fe9378-d30f-4096-9953-fe7e7fd04b6f
-- title:
--   Wach Coordinates: cuts Of cuts
-- statement:
--   The Wach Coordinates construction uses the cuts Of cuts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L49-L50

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

theorem Formalism.MainNotions.WachCoordinates.cutsOf_cuts {n j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)}
    {arcLen : ZMod n → ℕ} (h : CutsOK n j ty cuts arcLen) : (cutsOf h).cuts = cuts := by sorry

attribute [defeq] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
