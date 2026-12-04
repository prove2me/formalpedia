-- Prove2me | Theorems.hex_84.hex_91.Thm_LefebvreLemmas_nt_sum_three_sq_ne_four_pow_mul
-- name    : LefebvreLemmas.nt_sum_three_sq_ne_four_pow_mul
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:05:57.822985+00:00
-- url     : https://prove2.me/theorems/849130fa-d59f-53ed-a66f-4535deb5fc09
-- title:
--   Sum three sq ne four pow mul
-- statement:
--   For all natural numbers $k, m$ and all integers $a, b, c$, $a^2 + b^2 + c^2 \ne 4^k(8m+7)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (the elementary half of Legendre's three-square theorem)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Legendre's obstruction to sums of three squares.** No integer of the form `4ᵏ (8m + 7)` is a sum of three squares of integers. -/
theorem nt_sum_three_sq_ne_four_pow_mul (k m : ℕ) (a b c : ℤ) : a ^ 2 + b ^ 2 + c ^ 2 ≠ 4 ^ k * (8 * m + 7) := by
  sorry

end LefebvreLemmas
