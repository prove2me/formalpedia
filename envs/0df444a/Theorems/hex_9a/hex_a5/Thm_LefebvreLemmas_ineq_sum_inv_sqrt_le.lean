-- Prove2me | Theorems.hex_9a.hex_a5.Thm_LefebvreLemmas_ineq_sum_inv_sqrt_le
-- name    : LefebvreLemmas.ineq_sum_inv_sqrt_le
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:20.46579+00:00
-- url     : https://prove2.me/theorems/9aa5e6ac-b5f8-54f7-99a6-662d7c2c2451
-- title:
--   Sum inv sqrt le
-- statement:
--   For every integer $n \ge 1$,
--   $$\sum_{k=1}^{n} \frac{1}{\sqrt{k}} \le 2\sqrt{n} - 1.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_sum_inv_sqrt_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k ≤ 2 * Real.sqrt n - 1 := by sorry

end LefebvreLemmas
