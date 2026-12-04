-- Prove2me | Theorems.hex_bc.hex_68.Thm_LefebvreLemmas_ineq_le_central_binom_div_four_pow
-- name    : LefebvreLemmas.ineq_le_central_binom_div_four_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.607389+00:00
-- url     : https://prove2.me/theorems/bc68e896-509d-5d36-8894-451d2ad03508
-- title:
--   Central binom lower
-- statement:
--   For every integer $n \ge 1$,
--   $$\frac{1}{2\sqrt{n}} \le \frac{1}{4^n}\binom{2n}{n}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (Wallis-type bound on the central binomial coefficient).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_le_central_binom_div_four_pow (n : ℕ) (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt n) ≤ (n.centralBinom : ℝ) / 4 ^ n := by sorry

end LefebvreLemmas
