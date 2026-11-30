-- Prove2me | Theorems.hex_bf.hex_99.Thm_Formalism_MainNotions_WachCoordinates_size_of_sizesOK
-- name    : Formalism.MainNotions.WachCoordinates.size_of_sizesOK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:09:56.601974+00:00
-- url     : https://prove2.me/theorems/bf99b59f-379d-59e7-b29a-5ab2e2a86b85
-- title:
--   Wach Coordinates: size of sizes OK
-- statement:
--   The Wach Coordinates construction uses the size of sizes OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L286-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L286-L295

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

theorem Formalism.MainNotions.WachCoordinates.size_of_sizesOK {n : ℕ} {g S h : ℕ} {ty : ZMod n → LT} (hS : SizesOK g S h ty) (i : ZMod n)
    (hi : kdOf ty i ≠ Kind.thin) : g < bbOf ty i ∧ bbOf ty i + S ≤ h := by sorry
