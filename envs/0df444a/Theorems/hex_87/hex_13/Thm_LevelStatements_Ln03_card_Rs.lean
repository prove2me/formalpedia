-- Prove2me | Theorems.hex_87.hex_13.Thm_LevelStatements_Ln03_card_Rs
-- name    : LevelStatements.Ln03.card_Rs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:49:39.603966+00:00
-- url     : https://prove2.me/theorems/87139e4c-cf89-4fa5-9d3e-01e4645a4d19
-- title:
--   Ln03: card Rs
-- statement:
--   The Ln03 construction uses the card Rs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L146-L153

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]

theorem LevelStatements.Ln03.card_Rs {n : ℕ} {ζ : LL} (hζ : IsPrimitiveRoot ζ (l ^ n)) (s : ℕ) (hs : s < n) :
    (primitiveRoots (l ^ (s + 1)) LL).card = (l - 1) * l ^ s := by sorry
