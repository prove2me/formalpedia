-- Prove2me | Theorems.hex_54.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_le_rpow_natFraction_iff
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.le_rpow_natFraction_iff
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:56:26.437106+00:00
-- url     : https://prove2.me/theorems/54404202-d9e1-5b6f-94d8-de07db70bb6d
-- title:
--   le_rpow_natFraction_iff
-- statement:
--   The unchanged pinned rational-power lemma le_rpow_natFraction_iff.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/Powers.lean; Git blob f72ab059a3da71039168cbc53949507e99096b7c; source SHA-256 0af78c1f90ebf7607f77015c1a6075afd88369f18753568bfe08cbfd113e4463; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original statement and proof; namespace and import qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Theorems.hex_87.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_pow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower

/-- Lower rational-power comparison with the same nonnegative-base guards. -/
theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.le_rpow_natFraction_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n : ℕ} (hn : 0 < n) :
    y ≤ x ^ ((m : ℝ) / (n : ℝ)) ↔ y ^ n ≤ x ^ m := by sorry
