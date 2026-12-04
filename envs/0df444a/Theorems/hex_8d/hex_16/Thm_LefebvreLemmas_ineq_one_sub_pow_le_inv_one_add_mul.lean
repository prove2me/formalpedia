-- Prove2me | Theorems.hex_8d.hex_16.Thm_LefebvreLemmas_ineq_one_sub_pow_le_inv_one_add_mul
-- name    : LefebvreLemmas.ineq_one_sub_pow_le_inv_one_add_mul
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:08.27806+00:00
-- url     : https://prove2.me/theorems/8d160836-9c45-5d18-b2c9-08810c6fc535
-- title:
--   Reverse bernoulli
-- statement:
--   For every real $x \in [0,1]$ and every integer $n \ge 0$,
--   $$(1 - x)^n \le \frac{1}{1 + nx}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (from Bernoulli inequality and (1-x^2)^n <= 1).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_one_sub_pow_le_inv_one_add_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ 1 / (1 + n * x) := by sorry

end LefebvreLemmas
