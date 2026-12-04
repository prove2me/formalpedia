-- Prove2me | Theorems.hex_c3.hex_9b.Thm_LefebvreLemmas_comb_two_mul_sum_choose_lt_add_central
-- name    : LefebvreLemmas.comb_two_mul_sum_choose_lt_add_central
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:02.976554+00:00
-- url     : https://prove2.me/theorems/c39ba4ea-1de8-5859-8ead-74418999a57c
-- title:
--   Central row half sum
-- statement:
--   For every $n \in \mathbb{N}$, $\displaystyle 2\sum_{k=0}^{n-1}\binom{2n}{k} + \binom{2n}{n} = 4^{n}$, i.e. $\sum_{k<n}\binom{2n}{k} = \tfrac12\bigl(4^n-\binom{2n}{n}\bigr)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_two_mul_sum_choose_lt_add_central (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (2 * n).choose k + (2 * n).choose n = 4 ^ n := by sorry
end LefebvreLemmas
