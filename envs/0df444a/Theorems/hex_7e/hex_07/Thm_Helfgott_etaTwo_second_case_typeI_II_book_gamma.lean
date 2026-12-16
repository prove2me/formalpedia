-- Prove2me | Theorems.hex_7e.hex_07.Thm_Helfgott_etaTwo_second_case_typeI_II_book_gamma
-- name    : Helfgott.etaTwo_second_case_typeI_II_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:29:50.329703+00:00
-- url     : https://prove2.me/theorems/7e07aa4f-d18b-5267-b3a2-783e2525ecb5
-- title:
--   [H,§6.3.2] cases (a),(b): $|S_{\eta_2}|\le(0.0717L^2+3199.9L+8471)T^2+1.413L\sqrt L\,T^2\sqrt T+9L$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_typeI_II_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_typeI_II_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeI_II_book_gamma (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      (0.0717 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3199.9 * Real.log (z ^ (1 / 3 : ℝ)) + 8471.0) *
          (z ^ (1 / 3 : ℝ)) ^ 2 +
        1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
          ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) +
        3 * (3 * Real.log (z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
