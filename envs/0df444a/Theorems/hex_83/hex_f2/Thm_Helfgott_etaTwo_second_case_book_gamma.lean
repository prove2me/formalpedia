-- Prove2me | Theorems.hex_83.hex_f2.Thm_Helfgott_etaTwo_second_case_book_gamma
-- name    : Helfgott.etaTwo_second_case_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:31:26.536076+00:00
-- url     : https://prove2.me/theorems/83f2b737-68ec-5b8b-b069-2c7cf1456657
-- title:
--   Theorem 3.1.1, second case: $q>x^{1/3}/6\Rightarrow\|S_{\eta_2}(\alpha,x)\|\le 0.276\,x^{5/6}(\log x)^{3/2}+1234\,x^{2/3}\log x$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_book_gamma (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      0.276 * z ^ (5 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) +
        1234 * z ^ (2 / 3 : ℝ) * Real.log z := by sorry

end Helfgott
