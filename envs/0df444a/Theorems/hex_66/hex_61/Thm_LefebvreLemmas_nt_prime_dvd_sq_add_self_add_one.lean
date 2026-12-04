-- Prove2me | Theorems.hex_66.hex_61.Thm_LefebvreLemmas_nt_prime_dvd_sq_add_self_add_one
-- name    : LefebvreLemmas.nt_prime_dvd_sq_add_self_add_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:49:02.208658+00:00
-- url     : https://prove2.me/theorems/66618bad-9766-56fe-a199-828fa71e4edd
-- title:
--   Prime dvd sq add self add one
-- statement:
--   Let $p$ be a prime and $n \in \mathbb{N}$ with $p \mid n^2 + n + 1$. Then $p = 3$ or $p \equiv 1 \pmod 3$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Prime divisors of `n² + n + 1`.** If a prime `p` divides `n² + n + 1`, then `p = 3` or `p ≡ 1 (mod 3)`. -/
theorem nt_prime_dvd_sq_add_self_add_one (p n : ℕ) (hp : p.Prime) (h : p ∣ n ^ 2 + n + 1) : p = 3 ∨ p % 3 = 1 := by
  sorry

end LefebvreLemmas
