-- Prove2me | Theorems.hex_aa.hex_61.Thm_LevelStatements_Ln03_pow_mem_Rs
-- name    : LevelStatements.Ln03.pow_mem_Rs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:39.71825+00:00
-- url     : https://prove2.me/theorems/aa61f0e9-4925-4d04-b7ca-728b8b436b10
-- title:
--   Ln03: pow mem Rs
-- statement:
--   The Ln03 construction uses the pow mem Rs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L161-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L161-L166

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

theorem LevelStatements.Ln03.pow_mem_Rs (s : ℕ) (a : (ZMod (l ^ (s + 1)))ˣ) {ξ : LL}
    (hξ : ξ ∈ primitiveRoots (l ^ (s + 1)) LL) :
    ξ ^ (a : ZMod (l ^ (s + 1))).val ∈ primitiveRoots (l ^ (s + 1)) LL := by sorry
