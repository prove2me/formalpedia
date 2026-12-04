-- Prove2me | Theorems.hex_91.hex_88.Thm_LefebvreLemmas_nt_seven_dvd_two_pow
-- name    : LefebvreLemmas.nt_seven_dvd_two_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:49:04.482487+00:00
-- url     : https://prove2.me/theorems/918802e6-7b6e-5f2f-b5d7-15d0366fe316
-- title:
--   Seven dvd two pow
-- statement:
--   For every natural number $n$: $7 \mid 2^n - 1$ if and only if $3 \mid n$; and $7 \nmid 2^n + 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   International Mathematical Olympiad 1964, Problem 1

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **IMO 1964, Problem 1.** For every natural number `n`, `7 ∣ 2 ^ n - 1` holds exactly when `3 ∣ n`, and `7` never divides `2 ^ n + 1`. -/
theorem nt_seven_dvd_two_pow (n : ℕ) : (7 ∣ 2 ^ n - 1 ↔ 3 ∣ n) ∧ ¬ 7 ∣ 2 ^ n + 1 := by
  sorry

end LefebvreLemmas
