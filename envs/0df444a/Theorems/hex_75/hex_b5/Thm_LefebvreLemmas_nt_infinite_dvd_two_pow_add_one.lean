-- Prove2me | Theorems.hex_75.hex_b5.Thm_LefebvreLemmas_nt_infinite_dvd_two_pow_add_one
-- name    : LefebvreLemmas.nt_infinite_dvd_two_pow_add_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:48.881127+00:00
-- url     : https://prove2.me/theorems/75b50e2e-27ee-5f01-bb36-aab16e637b04
-- title:
--   Infinite dvd two pow add one
-- statement:
--   There are infinitely many natural numbers $n$ with $n \mid 2^n + 1$; for instance every $n = 3^k$ has this property.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Infinitely many `n` divide `2ⁿ + 1`.** The set `{n ∈ ℕ | n ∣ 2ⁿ + 1}` is infinite: it contains every power `3ᵏ`, since `3ᵏ⁺¹ ∣ 2^(3ᵏ) + 1`. -/
theorem nt_infinite_dvd_two_pow_add_one : Set.Infinite {n : ℕ | n ∣ 2 ^ n + 1} := by
  sorry

end LefebvreLemmas
