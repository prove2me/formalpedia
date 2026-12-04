-- Prove2me | Theorems.hex_5a.hex_97.Thm_LefebvreLemmas_nt_dvd_totient_pow_sub_one
-- name    : LefebvreLemmas.nt_dvd_totient_pow_sub_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:43.709413+00:00
-- url     : https://prove2.me/theorems/5a972998-c8f8-5462-8ca1-96b50fb11c60
-- title:
--   Dvd totient pow sub one
-- statement:
--   For all integers $a \ge 2$ and $n \ge 0$, $n \mid \varphi(a^n - 1)$, where $\varphi$ is Euler's totient function.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`n` divides `φ(aⁿ - 1)`.** For all natural numbers `a ≥ 2` and `n`, `n ∣ φ(a ^ n - 1)`: the multiplicative order of `a` modulo `aⁿ - 1` is exactly `n`. -/
theorem nt_dvd_totient_pow_sub_one (a n : ℕ) (ha : 2 ≤ a) : n ∣ (a ^ n - 1).totient := by
  sorry

end LefebvreLemmas
