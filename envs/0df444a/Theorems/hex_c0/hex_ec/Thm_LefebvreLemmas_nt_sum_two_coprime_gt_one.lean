-- Prove2me | Theorems.hex_c0.hex_ec.Thm_LefebvreLemmas_nt_sum_two_coprime_gt_one
-- name    : LefebvreLemmas.nt_sum_two_coprime_gt_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:05:58.400467+00:00
-- url     : https://prove2.me/theorems/c0ec33cd-50d6-54cf-a6f0-89f1b5418312
-- title:
--   Sum two coprime gt one
-- statement:
--   For every integer $n > 6$ there exist integers $a, b > 1$ with $a + b = n$ and $\gcd(a, b) = 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Every `n > 6` is a sum of two coprime integers greater than 1.** For `n` odd take `2 + (n - 2)`; for `n = 4k` take `(2k - 1) + (2k + 1)`; for `n = 4k + 2` take `(2k - 1) + (2k + 3)`. -/
theorem nt_sum_two_coprime_gt_one (n : ℕ) (hn : 6 < n) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a + b = n ∧ Nat.Coprime a b := by
  sorry

end LefebvreLemmas
