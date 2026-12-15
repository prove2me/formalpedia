-- Prove2me | Theorems.hex_d0.hex_f0.Thm_Helfgott_etaTwo_gx_first_case_book_bounded
-- name    : Helfgott.etaTwo_gx_first_case_book_bounded
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T22:12:23.198228+00:00
-- url     : https://prove2.me/theorems/d0f08c59-6f0b-522b-b511-be004fe2a964
-- title:
--   First-case gx bound (r <= 10^127)
-- statement:
--   First-case minor-arc bound with the explicit size restriction `r <= 10^127`, where `r = max 1 (|delta|/8) q`. Under this restriction the corrected Rosser-Schoenfeld totient ratio `q/phi(q) <= Frbook r` is available, and the 3.1.1 first-case core estimate converts to the `gxbook` bound. The unrestricted version must separate the very large `r` case because the decimal constant in `Frbook` truncates Euler's constant.
-- source:
--   Helfgott ternary Goldbach, minor-arc first case; size-bounded totient input

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_gx_first_case_book_bounded (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hr : 670 ≤ max 1 (|δ| / 8) * (q : ℝ))
    (hrT : max 1 (|δ| / 8) * (q : ℝ) ≤ 10 ^ 127) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ gxbook z (max 1 (|δ| / 8) * (q : ℝ)) * z := by sorry

end Helfgott
