-- Prove2me | Theorems.hex_49.hex_00.Thm_Helfgott_div_totient_Fr_precision_book
-- name    : Helfgott.div_totient_Fr_precision_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-09T08:17:11.737434+00:00
-- url     : https://prove2.me/theorems/49005eaf-9c52-586b-9f54-e1e4a71a14d1
-- statement:
--   For integers q >= 1 and reals r >= 670 with q <= r, the totient ratio satisfies q/phi(q) <= exp(gamma_0) * log(log r) + 2.50637 / log(log r), where gamma_0 = 0.5772156649015328606065120900824024 is the downward truncation of Euler's constant at 34 decimal places. This is the sharp form required by Helfgott's F(r) bound in the ternary Goldbach minor-arc estimates. It differs from the classical Rosser-Schoenfeld pointwise bound by a precision gap of about 5.5e-35 in the exponential constant: available platform certificates only give exp(gamma) with gamma bounded by 0.57722 or 2/3, too weak to recover exp(gamma_0). This node isolates that precision gap.

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem div_totient_Fr_precision_book (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r)
    (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ Real.exp (0.5772156649015328606065120900824024 : ℝ) *
      Real.log (Real.log r) + 2.50637 / Real.log (Real.log r) := by sorry

end Helfgott
