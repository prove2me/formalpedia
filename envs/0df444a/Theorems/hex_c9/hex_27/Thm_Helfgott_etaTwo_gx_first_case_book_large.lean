-- Prove2me | Theorems.hex_c9.hex_27.Thm_Helfgott_etaTwo_gx_first_case_book_large
-- name    : Helfgott.etaTwo_gx_first_case_book_large
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-15T22:20:31.820852+00:00
-- url     : https://prove2.me/theorems/c927dfc5-dfe4-5689-80d3-0574cafb6b62
-- title:
--   First-case gx bound for r > 10^127 (residual case)
-- statement:
--   Residual very-large-`r` case of the first-case gx bound, where $r=\max(1,|\delta|/8)q>10^{127}$. The corrected finite Rosser–Schoenfeld verification covers $r\le10^{127}$; beyond that range the truncated decimal Euler constant in `Frbook` no longer absorbs the true-$\gamma$ totient ratio uniformly, so this regime needs a separate argument (or a corrected numerical constant). Isolating it makes the pointwise-level reduction fully explicit.
-- source:
--   Helfgott ternary Goldbach, minor-arc first case; residual very large denominator regime

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_gx_first_case_book_large (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hr : 670 ≤ max 1 (|δ| / 8) * (q : ℝ))
    (hrT : 10 ^ 127 < max 1 (|δ| / 8) * (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ gxbook z (max 1 (|δ| / 8) * (q : ℝ)) * z := by sorry

end Helfgott
