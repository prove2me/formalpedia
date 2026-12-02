-- Prove2me | Theorems.hex_c1.hex_8a.Thm_LL_BoxSides1201_norm_box_right_grid
-- name    : LL_BoxSides1201.norm_box_right_grid
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T08:57:04.077126+00:00
-- url     : https://prove2.me/theorems/c18ac116-b2bb-55f6-ba95-414a569a9944
-- title:
--   $|g| \le 2$ at four grid points of the right side of the box
-- statement:
--   Let $g(s) = (s-1)\zeta(s)$, extended to an entire function. For each natural number $k < 4$, $|g(\tfrac{17}{10} + \bigl(1 + (k+\tfrac12)\tfrac14\bigr) i)| \le 2$.
-- source:
--   Lab decomposition of explicit zeta bounds for H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897; Euler Maclaurin bounds after E. C. Titchmarsh, The Theory of the Riemann Zeta Function, Section 2.1

import Mathlib

open Real Complex

namespace LL_BoxSides1201
theorem norm_box_right_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (17 / 10 + (1 + ((k : ℂ) + 1 / 2) * (1 / 4)) * I)‖ ≤ 2 := by sorry
end LL_BoxSides1201
