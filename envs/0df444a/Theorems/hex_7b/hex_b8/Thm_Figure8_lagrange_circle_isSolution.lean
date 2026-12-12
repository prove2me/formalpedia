-- Prove2me | Theorems.hex_7b.hex_b8.Thm_Figure8_lagrange_circle_isSolution
-- name    : Figure8.lagrange_circle_isSolution
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-11T22:47:19.113304+00:00
-- url     : https://prove2.me/theorems/7bb8d0ee-9104-5d32-8e65-27eff2fe6fea
-- title:
--   Lagrange's circle solves the three-body problem (sanity check)
-- statement:
--   **Sanity check (Lagrange's equilateral solution).** Let $r > 0$, $T > 0$, $\omega = 2\pi/T$ and suppose $r^3 \omega^2 \sqrt{3} = 1$. Then three unit masses at $r e^{i\omega(t + kT/3)}$, $k = 0, 1, 2$, solve Newton's equations: the choreography of the circle `circ r ω` with period $T$ satisfies `IsSolution`.
--
--   The three bodies form an equilateral triangle of side $\sqrt{3}\,r$; each feels a force of magnitude $1/(\sqrt{3}\,r^2)$ toward the centre, which equals the centripetal acceleration $\omega^2 r$. This checks the signs, the inverse-square law and the $kT/n$ spacing in the definitions.
-- source:
--   Lagrange (1772) equilateral relative equilibrium; see e.g. Chenciner-Montgomery 2000, Section 1

import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8

open ComplexConjugate

namespace Figure8

/-- **Lagrange circle (sanity check).** Three bodies equally spaced on a circle of radius `r`,
turning at angular speed `ω = 2π / T` with `ω² r³ √3 = 1`, solve Newton's equations as a
choreography. -/
theorem lagrange_circle_isSolution (r T : ℝ) (hr : 0 < r) (hT : 0 < T)
    (hrel : r ^ 3 * (2 * Real.pi / T) ^ 2 * √3 = 1) :
    IsSolution (choreography 3 (circ r (2 * Real.pi / T)) T) := by sorry

end Figure8
