-- Prove2me | Theorems.hex_63.hex_7e.Thm_LefebvreLemmas_nt_sylvester_frobenius_not_repr
-- name    : LefebvreLemmas.nt_sylvester_frobenius_not_repr
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:05:59.663332+00:00
-- url     : https://prove2.me/theorems/637e266d-fca0-5a2c-a668-6b0a5e8e7121
-- title:
--   Sylvester frobenius not repr
-- statement:
--   Let $a, b > 1$ be coprime integers. Then there are no $x, y \in \mathbb{N}$ with $ax + by = ab - a - b$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   J. J. Sylvester, Problem 7382, Mathematical Questions with their Solutions from the Educational Times 41 (1884), 21

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Sylvester's coin problem, the gap.** If `a, b > 1` are coprime, then `ab - a - b` is not of the form `ax + by` with `x, y ∈ ℕ`. -/
theorem nt_sylvester_frobenius_not_repr (a b : ℕ) (hab : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) (x y : ℕ) :
    a * x + b * y ≠ a * b - a - b := by
  sorry

end LefebvreLemmas
