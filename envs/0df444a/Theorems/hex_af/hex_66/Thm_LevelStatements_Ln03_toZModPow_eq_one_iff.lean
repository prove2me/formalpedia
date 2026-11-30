-- Prove2me | Theorems.hex_af.hex_66.Thm_LevelStatements_Ln03_toZModPow_eq_one_iff
-- name    : LevelStatements.Ln03.toZModPow_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:32.386062+00:00
-- url     : https://prove2.me/theorems/af66c37a-e43f-5e8e-9e63-27105a3dd906
-- title:
--   Ln03: to ZMod Pow eq one iff
-- statement:
--   The Ln03 construction uses the to ZMod Pow eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L31-L36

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

theorem LevelStatements.Ln03.toZModPow_eq_one_iff (k : ℕ) (x : ℤ_[l]) (hx : x - 1 ≠ 0) :
    PadicInt.toZModPow k x = 1 ↔ k ≤ (x - 1).valuation := by sorry
