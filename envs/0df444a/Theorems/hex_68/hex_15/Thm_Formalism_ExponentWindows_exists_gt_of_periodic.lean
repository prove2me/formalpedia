-- Prove2me | Theorems.hex_68.hex_15.Thm_Formalism_ExponentWindows_exists_gt_of_periodic
-- name    : Formalism.ExponentWindows.exists_gt_of_periodic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:15:44.237794+00:00
-- url     : https://prove2.me/theorems/681544e7-e965-4c13-be96-348064e25fc2
-- title:
--   Exponent Windows: exists gt of periodic
-- statement:
--   The Exponent Windows construction uses the exists gt of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L24-L29

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} {A F : ℕ → Prop}

theorem Formalism.ExponentWindows.exists_gt_of_periodic (hn : 0 < n) (hF0 : F 0) (hFper : ∀ y, F (y + n) ↔ F y) (x : ℕ) :
    {y | x < y ∧ F y}.Nonempty := by sorry
