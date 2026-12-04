-- Prove2me | Theorems.hex_4f.hex_35.Thm_LefebvreLemmas_comb_four_mul_sum_sq_mul_choose
-- name    : LefebvreLemmas.comb_four_mul_sum_sq_mul_choose
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:26.660342+00:00
-- url     : https://prove2.me/theorems/4f353e1c-9715-534e-9aa7-6b0908cac9fc
-- title:
--   Sum sq mul choose
-- statement:
--   For every $n \in \mathbb{N}$, $\displaystyle 4\sum_{k=0}^{n} k^2\binom{n}{k} = n(n+1)\,2^{n}$, i.e. $\sum_k k^2\binom nk = n(n+1)2^{n-2}$ for $n\ge 2$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_four_mul_sum_sq_mul_choose (n : ℕ) :
    4 * ∑ k ∈ Finset.range (n + 1), k ^ 2 * n.choose k = n * (n + 1) * 2 ^ n := by sorry
end LefebvreLemmas
