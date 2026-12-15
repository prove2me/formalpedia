-- Prove2me | Theorems.hex_79.hex_e6.Thm_Helfgott_etaTwo_first_case_core_book_v2_gamma_fixed
-- name    : Helfgott.etaTwo_first_case_core_book_v2_gamma_fixed
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T14:32:19.012506+00:00
-- url     : https://prove2.me/theorems/79e604cf-6142-5583-9697-dada2e218813
-- title:
--   First-case raw core bound (gamma pack, corrected node name)
-- statement:
--   Identical to etaTwo_first_case_core_book_v2; only Rbook appears (same definition in both packs). Recreation under a fresh name to avoid a judge bug tied to the original node name.
-- source:
--   etaTwo_first_case_core_book_v2 (repo proof via theorem_3_1_1_first)

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_first_case_core_book_v2_gamma_fixed (x δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hx : 2.16e20 ≤ x)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / x : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * x ^ (2 / 3 : ℝ))
    (hδ : |δ / x| ≤ 1 / ((q : ℝ) * (3 / 4 * x ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ x ^ (1 / 3 : ℝ) / 6) :
    ‖coordinatedExpSum etaTwo x α‖ ≤
      (Rbook x (max 2 (|δ| / 4) * (q : ℝ)) * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 0.8764) /
          √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * x +
        2.511 * x / √(max 2 (|δ| / 4) * (q : ℝ)) +
        2 * x / (max 2 (|δ| / 4) * (q : ℝ)) *
          ((q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 7.82) +
            13.66 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 37.55) +
        3.8 * x ^ (5 / 6 : ℝ) := by sorry

end Helfgott
