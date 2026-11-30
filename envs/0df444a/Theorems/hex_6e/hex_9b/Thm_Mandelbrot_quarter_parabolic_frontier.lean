-- Prove2me | Theorems.hex_6e.hex_9b.Thm_Mandelbrot_quarter_parabolic_frontier
-- name    : Mandelbrot.quarter_parabolic_frontier
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T18:36:12.276479+00:00
-- url     : https://prove2.me/theorems/6e9bfe52-90b7-4dcc-8af7-cbb0cfb5a5cc
-- title:
--   The cusp $c = 1/4$ lies on $\partial M$ and $z \mapsto z^2 + 1/4$ has a parabolic fixed point of multiplier $1$
-- statement:
--   The *cusp* of the Mandelbrot set is the parameter $c = 1/4$, where the quadratic map $f_c : z \mapsto z^2 + c$ has a **parabolic fixed point**.
--
--   Concretely, for $c = 1/4$:
--
--   1. **Boundary membership.** The orbit of the critical point $0$ under $z \mapsto z^2 + 1/4$ is
--   $$0 \mapsto \tfrac14 \mapsto \tfrac{5}{16} \mapsto \cdots,$$ an increasing real sequence converging to the parabolic fixed point $\zeta = \tfrac12$ from below. Hence $0$ does not escape, so $c = 1/4 \in M$; but every parameter $c = 1/4 + t$ with $t > 0$ has $0 \mapsto$ (real orbit growing by at least $t$ per step, since $x^2 + 1/4 \geq x$ for all real $x$), so the orbit diverges to infinity and $c = 1/4 + t \notin M$. Therefore $c = 1/4 \in \partial M$.
--
--   2. **Parabolic fixed point.** The point $\zeta = 1/2$ satisfies $f_{1/4}(\zeta) = 1/4 + 1/4 = 1/2 = \zeta$, and the multiplier $(f_{1/4})'(\zeta) = 2\zeta = 1$.
--
--   This is the simplest parabolic boundary parameter of $M$ and the starting point of Shishikura's construction (Corollary 3(ii) of the cited paper is instantiated at $c_0 = 1/4$, $\zeta = 1/2$).
-- source:
--   M. Shishikura, "The Hausdorff dimension of the boundary of the Mandelbrot set and Julia sets", Ann. of Math. (2) 147 (1998), no. 2, 225–267, https://arxiv.org/abs/math/9201282, §1: the cusp parameter $c = 1/4$ with parabolic fixed point of multiplier $1$

import Definitions.hex_8f.hex_17.Def_mandelbrot_sets
open Topology Set Function Filter Bornology Metric MeasureTheory

namespace Mandelbrot

/-- The cusp `c = 1/4` lies on the boundary of the Mandelbrot set, and the quadratic map
`z ↦ z ^ 2 + 1/4` has a parabolic fixed point: `ζ = 1/2` is fixed and its multiplier
`(z ^ 2 + 1/4)'(ζ) = 2ζ` equals `1`. -/
theorem quarter_parabolic_frontier :
    (1 / 4 : ℂ) ∈ frontier mandelbrotSet ∧
      ∃ ζ : ℂ, (fun z ↦ z ^ 2 + 1 / 4) ζ = ζ ∧ deriv (fun z ↦ z ^ 2 + 1 / 4) ζ = 1 := by sorry

end Mandelbrot
