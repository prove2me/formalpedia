-- Prove2me | Theorems.hex_4e.hex_39.Thm_LefebvreLemmas_ineq_log_one_add_le_cubic
-- name    : LefebvreLemmas.ineq_log_one_add_le_cubic
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:01.382963+00:00
-- url     : https://prove2.me/theorems/4e39bcb1-53fc-59c0-ac5e-c08dbe31ae48
-- title:
--   Log one add le
-- statement:
--   For every real $x \ge 0$,
--   $$\log(1+x) \le x - \frac{x^2}{2} + \frac{x^3}{3}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (third-order Taylor upper bound for log(1+x)).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_log_one_add_le_cubic (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by sorry

end LefebvreLemmas
