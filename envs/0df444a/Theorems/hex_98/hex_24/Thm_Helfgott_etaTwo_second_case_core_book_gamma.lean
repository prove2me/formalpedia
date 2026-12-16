-- Prove2me | Theorems.hex_98.hex_24.Thm_Helfgott_etaTwo_second_case_core_book_gamma
-- name    : Helfgott.etaTwo_second_case_core_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:31:08.10534+00:00
-- url     : https://prove2.me/theorems/9824f54c-e5aa-52cf-a6fa-75e77ea8560d
-- title:
--   Theorem 3.1.1, second case, in the variable $T=x^{1/3}$: $\|S_{\eta_2}\|\le 1.4341\,T^{5/2}(\log T)^{3/2}+3702\,T^2\log T$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_core_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_core_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_core_book_gamma (T δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hT : 6e6 ≤ T)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / (T ^ 3) : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2)
    (hδ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqT : T / 6 < (q : ℝ)) :
    ‖coordinatedExpSum etaTwo (T ^ 3) α‖ ≤
      1.4341 * (T ^ 2 * √T) * (Real.log T * √(Real.log T)) + 3702 * Real.log T * T ^ 2 := by sorry

end Helfgott
