-- Prove2me | Theorems.hex_af.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_affine_multiplier_order
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_affine_multiplier_order
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T02:25:00.735907+00:00
-- url     : https://prove2.me/theorems/afd4f2d4-e332-5d19-8d52-11459efc4564
-- title:
--   two knot affine multiplier order
-- statement:
--   Original exact two-knot algebra lemma two_knot_affine_multiplier_order, with every source hypothesis and both original knot values retained. See the formal statement for its exact identity or inequality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/TwoKnotAngularInterpolation.lean; Git blob 81e230bd535dca248a7fc298dfe6cbed346d3049; SHA-256 2bf28e4ac164f7d44684bc10f233af508340ee48fed076025950dde7f1667fd3. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and proof body retained; only root-name/import packaging. Public Mathlib definitions reused; no new definitions or held project dependencies.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance
import Theorems.hex_3e.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_product_lower
import Theorems.hex_d4.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_common_angular_nonneg

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_affine_multiplier_order {t0 t1 d c L0 L1 : ℝ}
    (hd : 0 ≤ d) (ht : t0 ≤ t1) (hL : L0 ≤ L1) :
    0 ≤ ((t0*d+c)-(t1*d+c))*(L0-L1) := by sorry
