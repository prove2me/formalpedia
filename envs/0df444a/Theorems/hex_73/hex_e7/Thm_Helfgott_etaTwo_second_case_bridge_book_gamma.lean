-- Prove2me | Theorems.hex_73.hex_e7.Thm_Helfgott_etaTwo_second_case_bridge_book_gamma
-- name    : Helfgott.etaTwo_second_case_bridge_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:30:48.328073+00:00
-- url     : https://prove2.me/theorems/73e78d07-4538-5026-bad8-baf9b79317d2
-- title:
--   [H,§6.3.2] case (c) bridge: $|S_{\eta_2}|\le1.434\,T^{5/2}(\log T)^{3/2}$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_bridge_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_bridge_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_bridge_book_gamma (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hlow : 2 * (z ^ (1 / 3 : ℝ) / 6) * (1 - (z ^ (1 / 3 : ℝ) / 6) / (3 / 4 * z ^ (2 / 3 : ℝ))) ≤
      |δ| * (q : ℝ) / 4) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      1.434 * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) *
        (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) := by sorry

end Helfgott
