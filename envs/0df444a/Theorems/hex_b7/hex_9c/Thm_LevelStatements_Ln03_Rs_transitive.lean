-- Prove2me | Theorems.hex_b7.hex_9c.Thm_LevelStatements_Ln03_Rs_transitive
-- name    : LevelStatements.Ln03.Rs_transitive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:42.682055+00:00
-- url     : https://prove2.me/theorems/b79ccdb8-8e46-41d2-9e33-a398b5329274
-- title:
--   Ln03: Rs transitive
-- statement:
--   The Ln03 construction uses the Rs transitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L168-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L168-L189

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

theorem LevelStatements.Ln03.Rs_transitive (s : ℕ) {ξ η : LL} (hξ : ξ ∈ primitiveRoots (l ^ (s + 1)) LL)
    (hη : η ∈ primitiveRoots (l ^ (s + 1)) LL) :
    ∃! a : (ZMod (l ^ (s + 1)))ˣ, ξ ^ (a : ZMod (l ^ (s + 1))).val = η := by sorry
