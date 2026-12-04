-- Prove2me | Theorems.hex_8a.hex_75.Thm_LefebvreLemmas_nt_factorial_not_isSquare
-- name    : LefebvreLemmas.nt_factorial_not_isSquare
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:45.561816+00:00
-- url     : https://prove2.me/theorems/8a7566b7-07f8-5d1f-b6bd-bbfe7376f6f8
-- title:
--   Factorial not issquare
-- statement:
--   For every integer $n \ge 2$, $n!$ is not a perfect square.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (consequence of Bertrand's postulate)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`n!` is never a square for `n ≥ 2`.** By Bertrand's postulate there is a prime `p` with `n/2 < p ≤ n`, and `p` divides `n!` exactly once. -/
theorem nt_factorial_not_isSquare (n : ℕ) (hn : 2 ≤ n) : ¬ IsSquare n.factorial := by
  sorry

end LefebvreLemmas
