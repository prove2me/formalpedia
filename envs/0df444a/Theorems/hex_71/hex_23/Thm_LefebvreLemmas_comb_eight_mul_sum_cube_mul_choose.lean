-- Prove2me | Theorems.hex_71.hex_23.Thm_LefebvreLemmas_comb_eight_mul_sum_cube_mul_choose
-- name    : LefebvreLemmas.comb_eight_mul_sum_cube_mul_choose
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:24.576671+00:00
-- url     : https://prove2.me/theorems/71239d4a-f104-5a0a-9655-053d829efb1c
-- title:
--   Sum cube mul choose
-- statement:
--   For every $n \in \mathbb{N}$, $\displaystyle 8\sum_{k=0}^{n} k^3\binom{n}{k} = n^2(n+3)\,2^{n}$ (third moment of the binomial row).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_eight_mul_sum_cube_mul_choose (n : ℕ) :
    8 * ∑ k ∈ Finset.range (n + 1), k ^ 3 * n.choose k = n ^ 2 * (n + 3) * 2 ^ n := by sorry
end LefebvreLemmas
