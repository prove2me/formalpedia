-- Prove2me | Theorems.hex_ba.hex_5e.Thm_LefebvreLemmas_ineq_factorial_le_half_succ_pow
-- name    : LefebvreLemmas.ineq_factorial_le_half_succ_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.098487+00:00
-- url     : https://prove2.me/theorems/ba5edc37-e3a5-52e7-95db-e24df66c4e8c
-- title:
--   Factorial le half pow
-- statement:
--   For every integer $n \ge 0$,
--   $$n! \le \Big(\frac{n+1}{2}\Big)^{n}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (AM-GM on 1,...,n; proved here via Bernoulli inequality).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_factorial_le_half_succ_pow (n : ℕ) : (n.factorial : ℝ) ≤ (((n : ℝ) + 1) / 2) ^ n := by sorry

end LefebvreLemmas
