-- Prove2me | Theorems.hex_91.hex_b8.Thm_LevelStatements_Ln03_pow_dvd_iff_le_valuation
-- name    : LevelStatements.Ln03.pow_dvd_iff_le_valuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:19:38.49089+00:00
-- url     : https://prove2.me/theorems/91b8d0b3-ed31-518e-abab-9e9fc3d25401
-- title:
--   Ln03: pow dvd iff le valuation
-- statement:
--   The Ln03 construction uses the pow dvd iff le valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EmultiplicityEqValuation.lean#L9-L14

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

theorem LevelStatements.Ln03.pow_dvd_iff_le_valuation (x : ℤ_[l]) (hx : x ≠ 0) (n : ℕ) :
    (l : ℤ_[l]) ^ n ∣ x ↔ n ≤ x.valuation := by sorry
