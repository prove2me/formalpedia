-- Prove2me | Theorems.hex_b1.hex_31.Thm_LefebvreLemmas_ineq_cyclic_sq_mul_add_le_four_div_27
-- name    : LefebvreLemmas.ineq_cyclic_sq_mul_add_le_four_div_27
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:13.968487+00:00
-- url     : https://prove2.me/theorems/b13138e4-b002-5196-8957-58f259021fd1
-- title:
--   Cyclic four 27
-- statement:
--   For nonnegative reals $a, b, c$ with $a + b + c = 1$,
--   $$a^2 b + b^2 c + c^2 a + abc \le \frac{4}{27}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (classical olympiad inequality; equality at (2/3, 1/3, 0) and cyclic shifts, and at (1/3,1/3,1/3)).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_cyclic_sq_mul_add_le_four_div_27 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    a ^ 2 * b + b ^ 2 * c + c ^ 2 * a + a * b * c ≤ 4 / 27 := by sorry

end LefebvreLemmas
