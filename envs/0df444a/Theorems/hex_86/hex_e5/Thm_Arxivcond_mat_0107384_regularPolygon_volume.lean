-- Prove2me | Theorems.hex_86.hex_e5.Thm_Arxivcond_mat_0107384_regularPolygon_volume
-- name    : Arxivcond_mat_0107384.regularPolygon_volume
-- status  : Proved
-- author  : @DerDachDecker
-- created : 2026-11-28T13:30:31.549735+00:00
-- url     : https://prove2.me/theorems/86e5929d-be6d-5cb7-a224-90574cbcbdde
-- title:
--   Area of a regular $n$-gon: $n r^2 \sin(\pi/n)\cos(\pi/n)$
-- statement:
--   Let $c\in\mathbb{R}^2$, $\theta\in\mathbb{R}$, $n\ge 3$ and $r\ge 0$. Let $P_n(r)$ be the closed regular $n$-gon with centre $c$ and circumradius $r$, i.e. the convex hull of the $n$ points $c+r(\cos(\theta+2\pi k/n),\sin(\theta+2\pi k/n))$, $k=0,\dots,n-1$. Then its area (two-dimensional Lebesgue measure) is
--   $$\operatorname{area}P_n(r)=n\,r^2\sin(\pi/n)\cos(\pi/n).$$
--   Geometrically, $P_n(r)$ is the union of $n$ congruent isosceles triangles with apex $c$, legs $r$ and apex angle $2\pi/n$, each of area $r^2\sin(\pi/n)\cos(\pi/n)=\tfrac12 r^2\sin(2\pi/n)$.
-- source:
--   Tuncer, How round is round? On accuracy in complex dielectric permittivity calculations: a finite-size scaling approach, arXiv:cond-mat/0107384v3 (2002), Sec. 4, Fig. 4 and eq. (12), PDF p. 8 (the area formula behind eq. (12)); child of Arxivcond_mat_0107384.regular_polygon_radius, part 1

import Mathlib
import Definitions.hex_13.hex_19.Def_Arxivcond_mat_0107384_Basic

open MeasureTheory

namespace Arxivcond_mat_0107384

theorem regularPolygon_volume (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    volume (regularPolygon n c r θ) =
      ENNReal.ofReal ((n : ℝ) * r ^ 2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n)) := by sorry

end Arxivcond_mat_0107384
