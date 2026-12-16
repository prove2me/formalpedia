-- Prove2me | Theorems.hex_94.hex_4e.Thm_Sublemma_MO_mo_141322
-- name    : Sublemma.MO.mo_141322
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:32.554481+00:00
-- url     : https://prove2.me/theorems/944e6559-b5f6-5413-a6a8-1f7a0f0360d0
-- title:
--   Characteristic polynomials of two weighted path matrices
-- statement:
--   Let $M_n$ be symmetric tridiagonal with zero diagonal and successive off-diagonal entries $a,a^2,a^2,\ldots$ for real $a$. For real $x$, the determinants of $xI-M_n$ at sizes three and four are
--
--   $$
--   x^3-(a^2+a^4)x,\qquad x^4-(a^2+2a^4)x^2+a^6,
--   $$
--
--   respectively.
-- source:
--   https://mathoverflow.net/questions/141322

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_141322 :
  let w (a : ℝ) (k : ℕ) : ℝ := if k = 0 then a else a ^ 2
  let M (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j =>
      if (j : ℕ) = (i : ℕ) + 1 then w a i
      else if (i : ℕ) = (j : ℕ) + 1 then w a j
      else 0
  ∀ a x : ℝ,
    (Matrix.scalar (Fin 3) x - M 3 a).det = x ^ 3 - (a ^ 2 + a ^ 4) * x ∧
    (Matrix.scalar (Fin 4) x - M 4 a).det = x ^ 4 - (a ^ 2 + 2 * a ^ 4) * x ^ 2 + a ^ 6 := by sorry
end Sublemma.MO
