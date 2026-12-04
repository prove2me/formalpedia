-- Prove2me | Theorems.hex_c9.hex_dd.Thm_LefebvreLemmas_nt_pythagorean_sixty_dvd_mul
-- name    : LefebvreLemmas.nt_pythagorean_sixty_dvd_mul
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:49:04.645728+00:00
-- url     : https://prove2.me/theorems/c9ddaf5d-698e-5985-8ff1-5c6e5708da2b
-- title:
--   Pythagorean sixty dvd mul
-- statement:
--   If $a, b, c \in \mathbb{Z}$ satisfy $a^2 + b^2 = c^2$, then $60 \mid abc$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Pythagorean triples: `60 ∣ abc`.** If integers `a, b, c` satisfy `a² + b² = c²`, then `60` divides `abc` (one leg is divisible by `3`, the legs' product by `4`, and one of the three numbers by `5`). -/
theorem nt_pythagorean_sixty_dvd_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 60 ∣ a * b * c := by
  sorry

end LefebvreLemmas
