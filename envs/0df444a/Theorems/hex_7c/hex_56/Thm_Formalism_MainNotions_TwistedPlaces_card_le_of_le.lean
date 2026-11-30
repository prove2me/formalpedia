-- Prove2me | Theorems.hex_7c.hex_56.Thm_Formalism_MainNotions_TwistedPlaces_card_le_of_le
-- name    : Formalism.MainNotions.TwistedPlaces.card_le_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:31.35142+00:00
-- url     : https://prove2.me/theorems/7c56716d-26e4-5146-9b67-11f06ccabce9
-- title:
--   Twisted Places: card le of le
-- statement:
--   The Twisted Places construction uses the card le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L874-L883
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L874-L883

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain

theorem Formalism.MainNotions.TwistedPlaces.card_le_of_le (T : Finset ℕ) (Y : ℝ) (hY : 0 ≤ Y) (hT : ∀ l ∈ T, 1 ≤ l ∧ (l : ℝ) ≤ Y) :
    (T.card : ℝ) ≤ Y := by sorry
