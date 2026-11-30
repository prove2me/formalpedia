-- Prove2me | Theorems.hex_c4.hex_ea.Thm_Formalism_MainNotions_WachCoordinates_two_thick
-- name    : Formalism.MainNotions.WachCoordinates.two_thick
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:02:35.408563+00:00
-- url     : https://prove2.me/theorems/c4ea204b-f061-5c4a-8a51-9eac31c340ab
-- title:
--   Wach Coordinates: two thick
-- statement:
--   The Wach Coordinates construction uses the two thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L263-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L263-L275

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

theorem Formalism.MainNotions.WachCoordinates.two_thick {n : ℕ} {ty : ZMod n → LT} {arcLen : ZMod n → ℕ} {c : ZMod n}
    (h : ro ty arcLen c ≤ 2) :
    ∃ t₀ t₁ : ℕ, ∀ s < arcLen c, s ≠ t₀ → s ≠ t₁ →
      Formalism.ExponentWindows.E.kindAt (kdOf ty) c s = Kind.thin := by sorry
