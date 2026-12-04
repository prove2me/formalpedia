-- Prove2me | Theorems.hex_d4.hex_d8.Thm_LefebvreLemmas_nt_three_pow_succ_dvd_two_pow_three_pow_add_one
-- name    : LefebvreLemmas.nt_three_pow_succ_dvd_two_pow_three_pow_add_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:06:06.337749+00:00
-- url     : https://prove2.me/theorems/d4d8cd05-3aa4-50b4-b8fe-07798ca86b47
-- title:
--   Three pow succ dvd two pow three pow add one
-- statement:
--   For every natural number $n$, $3^{n+1} \mid 2^{3^n} + 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (a special case of the lifting-the-exponent lemma)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`3ⁿ⁺¹` divides `2^(3ⁿ) + 1`.** For every natural number `n`, `3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1`. -/
theorem nt_three_pow_succ_dvd_two_pow_three_pow_add_one (n : ℕ) : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
  sorry

end LefebvreLemmas
