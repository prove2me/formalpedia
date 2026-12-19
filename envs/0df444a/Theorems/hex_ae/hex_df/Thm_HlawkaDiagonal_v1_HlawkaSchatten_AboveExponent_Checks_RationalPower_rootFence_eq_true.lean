-- Prove2me | Theorems.hex_ae.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_eq_true
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rootFence_eq_true
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:55:41.500239+00:00
-- url     : https://prove2.me/theorems/aedf3f9e-12ec-5c0e-bc22-507e3bdc78a5
-- title:
--   rootFence_eq_true
-- statement:
--   The unchanged pinned rational-power lemma rootFence_eq_true.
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

@[simp] theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rootFence_eq_true (I : RatBounds) (m n : ℕ) (L U : ℚ) :
    rootFence I m n L U = true ↔
      Valid I ∧ 0 ≤ I.lo ∧ 0 < n ∧ 0 ≤ L ∧ L ≤ U ∧
        L ^ n ≤ I.lo ^ m ∧ I.hi ^ m ≤ U ^ n := by sorry
