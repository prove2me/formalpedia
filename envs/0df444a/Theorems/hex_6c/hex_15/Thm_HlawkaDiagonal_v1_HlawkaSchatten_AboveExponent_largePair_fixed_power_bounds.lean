-- Prove2me | Theorems.hex_6c.hex_15.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_fixed_power_bounds
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePair_fixed_power_bounds
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:21:08.610262+00:00
-- url     : https://prove2.me/theorems/6c15f090-b107-5d37-bf96-1d6ce72943a2
-- title:
--   Fixed rational power bounds for the large-pair comparison
-- statement:
--   The three exact fixed real-power inequalities in largePair_fixed_power_bounds; no hypothesis or constant is changed.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/LargePairConstants.lean; Git blob 4f755cb9ccdee43dacbc7f8267c0aaf06694eace; source SHA-256 4103f38563199bb201aaf1c636a78bc9692b992a15952fb4f3b6c2b131980c20; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original fixed-power statement and private rational-power helper; mechanical namespace/import/header port only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-- The fixed power bounds used for the complementary coordinate. -/
theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePair_fixed_power_bounds :
    (7 / 10 : ℝ) ^ (27 / 10 : ℝ) < 2 / 5 ∧
      (3 / 10 : ℝ) ^ (27 / 10 : ℝ) < 1 / 25 ∧
      (3 / 10 : ℝ) ^ (13 / 4 : ℝ) < 1 / 50 := by sorry
