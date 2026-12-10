-- Prove2me | Theorems.hex_77.hex_f4.Thm_Helfgott_ramare_error_bound_book_v2
-- name    : Helfgott.ramare_error_bound_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T02:44:14.023433+00:00
-- url     : https://prove2.me/theorems/77f4a41b-e4b0-5ecd-969d-536f0ef56fa0
-- title:
--   Ramaré error bound with explicit c_E
-- statement:
--   For every d >= 1 and R >= 1, |G_q(R) - (phi(d)/d)(log R + c_E + S_d)| <= 7.284 R^(-1/3) f_1(d), with the explicit c_E = gamma + sum_p log p/(p(p-1)). This isolates the analytic Ramare estimate from the numerical evaluation of c_E.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem ramare_error_bound_book_v2 :
    ∀ d : ℕ, 1 ≤ d → ∀ R : ℝ, 1 ≤ R →
    |Gq d R - (Nat.totient d / d) * (Real.log R + Real.eulerMascheroniConstant + (∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) else 0) + Sq d)| ≤
      7.284 * R ^ (-(1 / 3 : ℝ)) * f1q d := by sorry

end Helfgott
