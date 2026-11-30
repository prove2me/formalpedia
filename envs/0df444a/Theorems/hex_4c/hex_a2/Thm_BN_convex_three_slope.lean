-- Prove2me | Theorems.hex_4c.hex_a2.Thm_BN_convex_three_slope
-- name    : BN.convex_three_slope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:49.274125+00:00
-- url     : https://prove2.me/theorems/4ca205fa-c6e8-5fb3-9804-00a8cc41db93
-- title:
--   BN: convex three slope
-- statement:
--   Three-slope comparison: for `0 < t < u < v` the displayed `3 × 3` minor
--   expression is nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L105-L114
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L105-L114

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}

theorem BN.convex_three_slope
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) {t u v : ℝ}
    (ht : 0 < t) (htu : t < u) (huv : u < v) :
    0 ≤ (u - t) * (f v - f t) - (v - t) * (f u - f t) := by sorry
