-- Prove2me | Theorems.hex_7a.hex_55.Thm_BraidsLinksMCG_adjacent_complex_right_clearance_child_v1
-- name    : BraidsLinksMCG.adjacent_complex_right_clearance_child_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-23T18:17:57.953867+00:00
-- url     : https://prove2.me/theorems/7a55911d-b566-44c5-9769-ac3d9a7a0d47
-- title:
--   The complex right point remains outside the punctures
-- statement:
--   A complex separation vector of norm r shifts a real center c by half its rightward direction; under the quarter-unit margin, this point remains to the right of n.
-- source:
--   Source-faithful complex-coordinate obligation for adjacentHomotopyRight_re in open leaf a5d61856-8526-4cf8-960c-b185fcf7fd81, candidate 2472. It composes the accepted norm-to-real-part bound and accepted adjacent right clearance arithmetic child, and isolates the Complex.re normalization used to prove the moving strand avoids every fixed puncture.

import Mathlib
import Theorems.hex_25.hex_41.Thm_BraidsLinksMCG_adjacent_left_clearance_arith_child_v1
import Theorems.hex_cd.hex_db.Thm_BraidsLinksMCG_adjacent_right_clearance_arith_child_v1
namespace BraidsLinksMCG
theorem adjacent_complex_right_clearance_child_v1 (n c r : ℝ) (z : ℂ)
    (hmargin : n + 1 / 4 ≤ c - r / 2) (hnorm : ‖z‖ = r) :
    n < (((c : ℂ) + (1 / 2 : ℂ) * z).re) := by sorry
end BraidsLinksMCG
