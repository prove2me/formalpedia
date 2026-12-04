-- Prove2me | Theorems.hex_7c.hex_db.Thm_LefebvreLemmas_comb_sum_neg_one_pow_mul_mul_choose_eq_zero
-- name    : LefebvreLemmas.comb_sum_neg_one_pow_mul_mul_choose_eq_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:03.082911+00:00
-- url     : https://prove2.me/theorems/7cdba2ec-482f-57ea-9b30-be3c722040ec
-- title:
--   Alt sum mul choose
-- statement:
--   For every integer $n \ge 2$, $\displaystyle \sum_{k=0}^{n}(-1)^k\,k\binom{n}{k} = 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_sum_neg_one_pow_mul_mul_choose_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * k * n.choose k = 0 := by sorry
end LefebvreLemmas
