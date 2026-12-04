-- Prove2me | Theorems.hex_69.hex_90.Thm_LefebvreLemmas_nt_consecutive_products_not_square
-- name    : LefebvreLemmas.nt_consecutive_products_not_square
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:38.245115+00:00
-- url     : https://prove2.me/theorems/6990c8ba-52c5-5e15-a5ef-8a3ba9ab3c57
-- title:
--   Consecutive products not square
-- statement:
--   For every integer $n \ge 1$, neither $n(n+1)$ nor $n(n+1)(n+2)(n+3)$ is a perfect square.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Products of two or four consecutive integers are not squares.** For every `n ≥ 1`, neither `n(n + 1)` nor `n(n + 1)(n + 2)(n + 3)` is a perfect square: they lie strictly between consecutive squares (`n(n+1)(n+2)(n+3) + 1 = (n² + 3n + 1)²`). -/
theorem nt_consecutive_products_not_square (n : ℕ) (hn : 0 < n) :
    ¬ IsSquare (n * (n + 1)) ∧ ¬ IsSquare (n * (n + 1) * (n + 2) * (n + 3)) := by
  sorry

end LefebvreLemmas
