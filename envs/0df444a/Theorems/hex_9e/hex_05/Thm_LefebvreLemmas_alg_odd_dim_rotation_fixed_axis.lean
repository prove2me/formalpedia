-- Prove2me | Theorems.hex_9e.hex_05.Thm_LefebvreLemmas_alg_odd_dim_rotation_fixed_axis
-- name    : LefebvreLemmas.alg_odd_dim_rotation_fixed_axis
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.587225+00:00
-- url     : https://prove2.me/theorems/9e0503ec-f744-521b-a0d2-bd874ba85293
-- title:
--   Odd dim rotation fixed axis
-- statement:
--   Let $n$ be odd and $A \in SO(n)$, i.e. $A A^{\mathsf T} = I$ and $\det A = 1$. Then $\det(A - I) = 0$:
--   $1$ is an eigenvalue of $A$, so every rotation of an odd-dimensional Euclidean space fixes a line.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Euler's rotation theorem (L. Euler, 1776) in its standard linear-algebra form for odd dimension; textbook exercise.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_odd_dim_rotation_fixed_axis {n : ℕ} (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A.transpose = 1)
    (hdet : A.det = 1) : (A - 1).det = 0 := by sorry
end LefebvreLemmas
