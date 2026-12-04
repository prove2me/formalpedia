-- Prove2me | Theorems.hex_89.hex_56.Thm_LefebvreLemmas_ineq_sum_inv_sqrt_ge
-- name    : LefebvreLemmas.ineq_sum_inv_sqrt_ge
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:19.807567+00:00
-- url     : https://prove2.me/theorems/8956c38e-56bc-59dd-9939-94e16df07eec
-- title:
--   Sum inv sqrt ge
-- statement:
--   For every integer $n \ge 0$,
--   $$\sum_{k=1}^{n} \frac{1}{\sqrt{k}} \ge 2\left(\sqrt{n+1} - 1\right).$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_sum_inv_sqrt_ge (n : ℕ) :
    2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k := by sorry

end LefebvreLemmas
