-- Prove2me | Theorems.hex_ca.hex_94.Thm_LefebvreLemmas_nt_prime_three_mod_four_dvd_sq_add_sq
-- name    : LefebvreLemmas.nt_prime_three_mod_four_dvd_sq_add_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:49:02.459675+00:00
-- url     : https://prove2.me/theorems/ca944343-b269-5e27-9503-713cbe9e48ca
-- title:
--   Prime three mod four dvd sq add sq
-- statement:
--   Let $p$ be a prime with $p \equiv 3 \pmod 4$, and let $a, b \in \mathbb{Z}$ with $p \mid a^2 + b^2$. Then $p \mid a$ and $p \mid b$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Primes `≡ 3 (mod 4)` dividing a sum of two squares.** If `p` is a prime with `p % 4 = 3` and `p ∣ a² + b²` for integers `a, b`, then `p ∣ a` and `p ∣ b`. -/
theorem nt_prime_three_mod_four_dvd_sq_add_sq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  sorry

end LefebvreLemmas
