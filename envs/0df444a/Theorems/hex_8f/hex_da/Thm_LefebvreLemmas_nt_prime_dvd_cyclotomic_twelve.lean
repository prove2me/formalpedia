-- Prove2me | Theorems.hex_8f.hex_da.Thm_LefebvreLemmas_nt_prime_dvd_cyclotomic_twelve
-- name    : LefebvreLemmas.nt_prime_dvd_cyclotomic_twelve
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:58.108801+00:00
-- url     : https://prove2.me/theorems/8fdabea7-b3d2-573e-b65c-c4aff190b06d
-- title:
--   Prime dvd cyclotomic twelve
-- statement:
--   Let $p$ be a prime and $n \in \mathbb{Z}$ with $p \mid n^4 - n^2 + 1$. Then $p \equiv 1 \pmod{12}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (prime divisors of the cyclotomic value Phi_12(n) = n^4 - n^2 + 1)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Prime divisors of `n⁴ - n² + 1`.** If a prime `p` divides `n⁴ - n² + 1 = Φ₁₂(n)` for an integer `n`, then `p ≡ 1 (mod 12)`. -/
theorem nt_prime_dvd_cyclotomic_twelve (p : ℕ) (n : ℤ) (hp : p.Prime) (h : (p : ℤ) ∣ n ^ 4 - n ^ 2 + 1) : p % 12 = 1 := by
  sorry

end LefebvreLemmas
