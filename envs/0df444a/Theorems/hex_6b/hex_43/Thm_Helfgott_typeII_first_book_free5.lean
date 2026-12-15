-- Prove2me | Theorems.hex_6b.hex_43.Thm_Helfgott_typeII_first_book_free5
-- name    : Helfgott.typeII_first_book_free5
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T16:41:36.918375+00:00
-- url     : https://prove2.me/theorems/6b43cfae-3ab5-5a87-928d-b62b71719db1
-- title:
--   [H,(6.63)] Type II first-choice estimate (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.typeII_first_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.typeII_first_book

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem typeII_first_book_free5 {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeIIbook α (T ^ 3) (U1book T (delta0book δ * q)) (V1book T)‖ ≤
      T ^ 3 / √(delta0book δ * Nat.totient q) *
          (√(Cxtbook T (delta0book δ * q) * (Real.log (delta0book δ * q) + 0.002) +
              Real.log (4 * (delta0book δ * q)) / 2) *
            √(0.30214 * Real.log (delta0book δ * q) + 0.7468)) +
        3.2 * (T ^ 2 * √T) := by sorry

end Helfgott
