-- Prove2me | Theorems.hex_c5.hex_f3.Thm_LefebvreLemmas_comb_two_mul_sum_mul_choose_sq
-- name    : LefebvreLemmas.comb_two_mul_sum_mul_choose_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:26.69948+00:00
-- url     : https://prove2.me/theorems/c5f3a9ce-b02e-5946-8a25-99d21800af33
-- title:
--   Sum mul choose sq
-- statement:
--   For every $n \in \mathbb{N}$, $\displaystyle 2\sum_{k=0}^{n} k\binom{n}{k}^{2} = n\binom{2n}{n}$, equivalently $\sum_k k\binom nk^2 = n\binom{2n-1}{n-1}$ for $n \ge 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_two_mul_sum_mul_choose_sq (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), k * n.choose k ^ 2 = n * (2 * n).choose n := by sorry
end LefebvreLemmas
