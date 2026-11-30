-- Prove2me | Theorems.hex_62.hex_f1.Thm_Formalism_MainNotions_WachCoordinates_textWord_of
-- name    : Formalism.MainNotions.WachCoordinates.textWord_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:10:04.514048+00:00
-- url     : https://prove2.me/theorems/62f1afbc-7acc-53cc-a5d0-9ca232315f5c
-- title:
--   Wach Coordinates: text Word of
-- statement:
--   The Wach Coordinates construction uses the text Word of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L277-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L277-L284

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

theorem Formalism.MainNotions.WachCoordinates.textWord_of {n : ℕ} (l a₀ : ℕ) {ty : ZMod n → LT} {cuts : Finset (ZMod n)}
    {arcLen : ZMod n → ℕ} (hT : ThickLe2 ty cuts arcLen) (hW : WordOK l a₀ ty cuts arcLen)
    (c : ZMod n) (hc : c ∈ cuts) :
    Formalism.ExponentWindows.E.TextWord l (arcLen c) a₀ (Formalism.ExponentWindows.E.sizeAt (bbOf ty) c)
      (Formalism.ExponentWindows.E.kindAt (kdOf ty) c) := by sorry
