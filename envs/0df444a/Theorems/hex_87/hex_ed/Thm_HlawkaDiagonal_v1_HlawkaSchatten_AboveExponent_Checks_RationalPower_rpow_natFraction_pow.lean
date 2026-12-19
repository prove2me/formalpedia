-- Prove2me | Theorems.hex_87.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_pow
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rpow_natFraction_pow
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:55:41.616955+00:00
-- url     : https://prove2.me/theorems/87ed19b7-226e-5a87-a64d-b1233dc73014
-- title:
--   rpow_natFraction_pow
-- statement:
--   The unchanged pinned rational-power lemma rpow_natFraction_pow.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/Powers.lean; Git blob f72ab059a3da71039168cbc53949507e99096b7c; source SHA-256 0af78c1f90ebf7607f77015c1a6075afd88369f18753568bfe08cbfd113e4463; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original statement and proof; namespace and import qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower

/-- Raising a nonnegative rational power to its positive denominator. -/
theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rpow_natFraction_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (x ^ ((m : ℝ) / (n : ℝ))) ^ n = x ^ m := by sorry
