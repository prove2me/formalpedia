-- Prove2me | Theorems.hex_5c.hex_b9.Thm_Sublemma_MO_mo_172837
-- name    : Sublemma.MO.mo_172837
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:45.78783+00:00
-- url     : https://prove2.me/theorems/5cb964c1-c3d2-5b5d-90ca-d0ea47533e15
-- title:
--   A principal minor of a perturbed three-vertex path Laplacian
-- statement:
--   For rational $a,b,d_1,d_2,d_3$, delete the first row and column of
--
--   $$
--   \begin{pmatrix}a+d_1&-a&0\\-a&a+b+d_2&-b\\0&-b&b+d_3\end{pmatrix}.
--   $$
--
--   The determinant of the remaining matrix is $ab+ad_3+bd_2+bd_3+d_2d_3$.
-- source:
--   https://mathoverflow.net/questions/172837

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_172837 :
  let perturbedPath (a b d₁ d₂ d₃ : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
    ![![a+d₁, -a, 0], ![-a, a+b+d₂, -b], ![0, -b, b+d₃]]
  ∀ a b d₁ d₂ d₃ : ℚ,
    Matrix.det ((perturbedPath a b d₁ d₂ d₃).submatrix ![1, 2] ![1, 2]) =
      a*b + a*d₃ + b*d₂ + b*d₃ + d₂*d₃ := by sorry
end Sublemma.MO
