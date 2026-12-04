-- Prove2me | Theorems.hex_cb.hex_7d.Thm_LefebvreLemmas_nt_twentyfour_dvd_prime_sq_sub_one
-- name    : LefebvreLemmas.nt_twentyfour_dvd_prime_sq_sub_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:06:09.536819+00:00
-- url     : https://prove2.me/theorems/cb7d8383-1c62-59d0-9605-ba154522cd3b
-- title:
--   Twentyfour dvd prime sq sub one
-- statement:
--   Let $p \ge 5$ be a prime. Then $24 \mid p^2 - 1$, that is, $p^2 \equiv 1 \pmod{24}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Squares of primes beyond 3 are 1 modulo 24.** For every prime `p ≥ 5`, `24` divides `p ^ 2 - 1`. -/
theorem nt_twentyfour_dvd_prime_sq_sub_one (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  sorry

end LefebvreLemmas
