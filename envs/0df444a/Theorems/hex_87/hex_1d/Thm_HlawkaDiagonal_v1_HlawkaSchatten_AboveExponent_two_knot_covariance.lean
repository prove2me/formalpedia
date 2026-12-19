-- Prove2me | Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_covariance
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T02:23:14.854845+00:00
-- url     : https://prove2.me/theorems/871d5451-2ae2-5928-b657-1b4d1ae432e8
-- title:
--   two knot covariance
-- statement:
--   Original exact two-knot algebra lemma two_knot_covariance, with every source hypothesis and both original knot values retained. See the formal statement for its exact identity or inequality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/TwoKnotAngularInterpolation.lean; Git blob 81e230bd535dca248a7fc298dfe6cbed346d3049; SHA-256 2bf28e4ac164f7d44684bc10f233af508340ee48fed076025950dde7f1667fd3. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and proof body retained; only root-name/import packaging. Public Mathlib definitions reused; no new definitions or held project dependencies.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_covariance {a b x0 x1 y0 y1 : ℝ} (hab : a+b=1) :
    a*x0*y0+b*x1*y1-(a*x0+b*x1)*(a*y0+b*y1) = a*b*(x0-x1)*(y0-y1) := by sorry
