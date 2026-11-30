-- Prove2me | Theorems.hex_7e.hex_7f.Thm_Formalism_MainNotions_WachCoordinates_exponent_window_subset_short
-- name    : Formalism.MainNotions.WachCoordinates.exponent_window_subset_short
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:01:45.031988+00:00
-- url     : https://prove2.me/theorems/7e7f3c70-9f22-4141-af98-5e1675e06174
-- title:
--   Wach Coordinates: exponent window subset short
-- statement:
--   The Wach Coordinates construction uses the exponent window subset short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L131-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L131-L155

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

theorem Formalism.MainNotions.WachCoordinates.exponent_window_subset_short (g h S : ℕ) (hgh : g ≤ h) (kind : Kind) (b : ℕ) (hb : kind ≠ Kind.thin → b + S ≤ h) :
    ∃ w ∈ wins g h, Formalism.ExponentWindows.E.win2 kind g b ⊆ Finset.Ico (-(g : ℤ)) (-(g : ℤ) + (g : ℕ)) ∪ w := by sorry
