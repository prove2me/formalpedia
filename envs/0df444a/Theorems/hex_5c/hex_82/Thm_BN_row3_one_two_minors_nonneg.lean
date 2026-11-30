-- Prove2me | Theorems.hex_5c.hex_82.Thm_BN_row3_one_two_minors_nonneg
-- name    : BN.row3_one_two_minors_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:40.748917+00:00
-- url     : https://prove2.me/theorems/5c8287d3-fae4-53aa-af6e-f436e69286ae
-- title:
--   BN: row3 one two minors nonneg
-- statement:
--   Every `1 × 1` and `2 × 2` minor of two increasing rows `(1, t, f t)`,
--   `(1, u, f u)` is nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L87-L99
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L87-L99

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

theorem BN.row3_one_two_minors_nonneg
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0)
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) {t u : ℝ}
    (ht : 0 < t) (htu : t ≤ u) :
    (∀ j : Fin 3, 0 ≤ row3 f t j) ∧
      0 ≤ u - t ∧ 0 ≤ f u - f t ∧ 0 ≤ t * f u - u * f t := by sorry
