-- Prove2me | Theorems.hex_a6.hex_1c.Thm_LefebvreLemmas_comb_sum_choose_add_div_two_pow
-- name    : LefebvreLemmas.comb_sum_choose_add_div_two_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:44.821142+00:00
-- url     : https://prove2.me/theorems/a61cd901-bf95-505e-b81d-2d587d43183a
-- title:
--   Sum choose add div two pow
-- statement:
--   For every $n \in \mathbb{N}$, $\displaystyle \sum_{k=0}^{n}\binom{n+k}{k}\,2^{-k} = 2^{n}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_sum_choose_add_div_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((n + k).choose k : ℚ) / 2 ^ k = 2 ^ n := by sorry
end LefebvreLemmas
