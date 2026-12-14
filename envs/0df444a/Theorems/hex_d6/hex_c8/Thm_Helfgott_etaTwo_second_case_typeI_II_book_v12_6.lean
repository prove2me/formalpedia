-- Prove2me | Theorems.hex_d6.hex_c8.Thm_Helfgott_etaTwo_second_case_typeI_II_book_v12_6
-- name    : Helfgott.etaTwo_second_case_typeI_II_book_v12_6
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T13:28:48.56738+00:00
-- url     : https://prove2.me/theorems/d6c8762c-8f64-5fe4-a5fb-e9cd208fb2d7
-- title:
--   typeI_II clean5
-- statement:
--   typeI_II via clean top typeII.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeI_II_book_v12_6 (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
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
