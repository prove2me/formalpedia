-- Prove2me | Theorems.hex_4e.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra4
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra4
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-14T23:39:07.561727+00:00
-- url     : https://prove2.me/theorems/4ea27d98-8aae-5a13-bc24-82799334461d
-- title:
--   MAIN low-cell 13 tetrahedral certificate tetra4
-- statement:
--   Under the four exact affine nonnegativity hypotheses in the original source tetra4, construct eight nonnegative weights summing to one whose vertex-weighted coordinates are a,b,m. All coefficients and hypotheses are retained verbatim.
-- source:
--   Ezzeri Esa, Hlawka diagonal, source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainGeometryFinal/LowCell13Final.lean; Git blob ab93232ebf134b725f67cdb8d132dfabf511ce62; SHA-256 a4a152a025c76c02ba6c159a106f8c040d860e3653872829b6fefd16446f7b63. Port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Only module/public-import syntax and namespace adapted. Original closed-cell bounds, vertices and coverage claim retained; twelve original private proof helpers remain local. Selected original private lemma HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra4; mathematical type and proof body unchanged.

import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ))
    (hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ))
    (hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ))
    (hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by sorry
