-- Prove2me | Theorems.hex_9b.hex_a9.Thm_LefebvreLemmas_ineq_sum_inv_sq_le_two_sub
-- name    : LefebvreLemmas.ineq_sum_inv_sq_le_two_sub
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:19.262483+00:00
-- url     : https://prove2.me/theorems/9ba9dc18-6362-5f52-abff-db946dd0093a
-- title:
--   Sum inv sq le
-- statement:
--   For every integer $n \ge 1$,
--   $$\sum_{k=1}^{n} \frac{1}{k^2} \le 2 - \frac{1}{n}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (telescoping bound 1/k^2 <= 1/(k-1) - 1/k).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_sum_inv_sq_le_two_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by sorry

end LefebvreLemmas
