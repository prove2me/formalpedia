-- Prove2me | Theorems.hex_b6.hex_16.Thm_Helfgott_etaTwo_second_case_typeI1_book_gamma
-- name    : Helfgott.etaTwo_second_case_typeI1_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T00:38:55.908384+00:00
-- url     : https://prove2.me/theorems/b6164585-d50a-5f7e-b538-35f643ec49d3
-- title:
--   Case (a)/(b), Type I, log part: |S_{I,log}| ≤ (0.0407 L²+14.1 L+15.7)T² (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_typeI1_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_typeI1_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open Real
open Helfgott

namespace Helfgott

theorem etaTwo_second_case_typeI1_book_gamma (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeILog α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)‖ ≤
      (0.0407 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 14.1 * Real.log (z ^ (1 / 3 : ℝ)) + 15.7) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by sorry

end Helfgott
