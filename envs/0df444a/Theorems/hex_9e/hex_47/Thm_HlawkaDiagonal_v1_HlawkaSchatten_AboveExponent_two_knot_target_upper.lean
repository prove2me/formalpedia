-- Prove2me | Theorems.hex_9e.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_target_upper
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_target_upper
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T02:25:42.647202+00:00
-- url     : https://prove2.me/theorems/9e47557a-b808-5747-94ae-a0d116c8a1aa
-- title:
--   two knot target upper
-- statement:
--   Original exact two-knot algebra lemma two_knot_target_upper, with every source hypothesis and both original knot values retained. See the formal statement for its exact identity or inequality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/TwoKnotAngularInterpolation.lean; Git blob 81e230bd535dca248a7fc298dfe6cbed346d3049; SHA-256 2bf28e4ac164f7d44684bc10f233af508340ee48fed076025950dde7f1667fd3. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and proof body retained; only root-name/import packaging. Public Mathlib definitions reused; no new definitions or held project dependencies.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance
import Theorems.hex_3e.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_product_lower
import Theorems.hex_d4.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_common_angular_nonneg
import Theorems.hex_af.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_affine_multiplier_order

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_target_upper {a b L0 L1 ell S E : ℝ}
    (hab : a+b=1) (hS : 1 ≤ S) (hell : ell ≤ a*L0+b*L1) :
    a*((2-L0)*S+L0+E)+b*((2-L1)*S+L1+E) ≤ (2-ell)*S+ell+E := by sorry
