-- Prove2me | Theorems.hex_5a.hex_27.Thm_LL_BoxSides1201_norm_box_top_grid
-- name    : LL_BoxSides1201.norm_box_top_grid
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T08:56:23.691164+00:00
-- url     : https://prove2.me/theorems/5a271795-fed1-5d52-875a-ae064fd997c1
-- title:
--   $|g| \le 2$ at four grid points of the top side of the box
-- statement:
--   Let $g(s) = (s-1)\zeta(s)$, extended to an entire function. For each natural number $k < 4$, $|g(\tfrac12 + (k+\tfrac12)\tfrac{3}{10} + 2i)| \le 2$.
-- source:
--   Lab decomposition of explicit zeta bounds for H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897; Euler Maclaurin bounds after E. C. Titchmarsh, The Theory of the Riemann Zeta Function, Section 2.1

import Mathlib

open Real Complex

namespace LL_BoxSides1201
theorem norm_box_top_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (1 / 2 + ((k : ℂ) + 1 / 2) * (3 / 10) + 2 * I)‖ ≤ 2 := by sorry
end LL_BoxSides1201
