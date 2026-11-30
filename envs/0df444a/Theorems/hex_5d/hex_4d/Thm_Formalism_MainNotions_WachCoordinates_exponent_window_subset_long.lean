-- Prove2me | Theorems.hex_5d.hex_4d.Thm_Formalism_MainNotions_WachCoordinates_exponent_window_subset_long
-- name    : Formalism.MainNotions.WachCoordinates.exponent_window_subset_long
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:01:48.018316+00:00
-- url     : https://prove2.me/theorems/5d4df3e6-6f5b-4742-bcf3-9273a707052e
-- title:
--   Wach Coordinates: exponent window subset long
-- statement:
--   The Wach Coordinates construction uses the exponent window subset long property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L157-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L157-L188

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

theorem Formalism.MainNotions.WachCoordinates.exponent_window_subset_long (g G S η h : ℕ) (hG : G ≤ g) (hS : S ≤ g) (hη : η ≤ g) (hgh : g ≤ h) (kind : Kind)
    (b : ℕ) (hb : kind ≠ Kind.thin → b + S ≤ h) :
    ∃ w ∈ wins g h, Formalism.ExponentWindows.E.win4 kind g G S η b ⊆
      Finset.Ico (-(max G η : ℕ) - (g : ℤ)) (-(max G η : ℕ) - (g : ℤ) + (2 * max G η + g : ℕ)) ∪ w := by sorry
