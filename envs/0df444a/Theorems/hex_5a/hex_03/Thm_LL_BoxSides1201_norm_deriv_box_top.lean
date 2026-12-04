-- Prove2me | Theorems.hex_5a.hex_03.Thm_LL_BoxSides1201_norm_deriv_box_top
-- name    : LL_BoxSides1201.norm_deriv_box_top
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T08:56:33.834871+00:00
-- url     : https://prove2.me/theorems/5a03d427-5a8e-55d3-945a-fb68519a238e
-- title:
--   $|g'| \le 1$ on the top side of the box
-- statement:
--   Let $g(s) = (s-1)\zeta(s)$, extended to an entire function. For every complex $w$ with $\tfrac12 \le \operatorname{Re} w \le \tfrac{17}{10}$ and $\operatorname{Im} w = 2$, $|g'(w)| \le 1$.
-- source:
--   Lab decomposition of explicit zeta bounds for H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897; Euler Maclaurin bounds after E. C. Titchmarsh, The Theory of the Riemann Zeta Function, Section 2.1

import Mathlib

open Real Complex

namespace LL_BoxSides1201
theorem norm_deriv_box_top (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : w.im = 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by sorry
end LL_BoxSides1201
