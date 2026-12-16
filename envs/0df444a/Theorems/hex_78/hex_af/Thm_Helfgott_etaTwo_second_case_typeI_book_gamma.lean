-- Prove2me | Theorems.hex_78.hex_af.Thm_Helfgott_etaTwo_second_case_typeI_book_gamma
-- name    : Helfgott.etaTwo_second_case_typeI_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T00:39:29.835671+00:00
-- url     : https://prove2.me/theorems/78af2506-4bee-53db-9827-a5bbe13b8d5d
-- title:
--   [H,§6.3.2] second choice, Type I block: $|S_{I,\log}|+|S_{I'}|\le(0.0717L^2+3199.9L+8471)T^2$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_typeI_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_typeI_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeI_book_gamma (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeILog α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)‖ +
        ‖typeI2 α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)
          (Nat.floor (z ^ (1 / 3 : ℝ) / 3) : ℝ)‖ ≤
      (0.0717 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3199.9 * Real.log (z ^ (1 / 3 : ℝ)) + 8471.0) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by sorry

end Helfgott
