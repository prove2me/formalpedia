-- Prove2me | Theorems.hex_bb.hex_97.Thm_LefebvreLemmas_geo_primitive_segment_no_interior_lattice_point
-- name    : LefebvreLemmas.geo_primitive_segment_no_interior_lattice_point
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:31.73736+00:00
-- url     : https://prove2.me/theorems/bb979665-0e91-57c2-a013-92e982c133fd
-- title:
--   Primitive segment no lattice point
-- statement:
--   Let $a,b\in\mathbb Z$ with $\gcd(a,b)=1$. Then there are no integers $x,y$ and rational $t$ with $0<t<1$ and $(x,y)=t\,(a,b)$; that is, the open segment joining $(0,0)$ to $(a,b)$ contains no point of $\mathbb Z^2$. (Writing $t=m/n$ in lowest terms, $n\mid a$ and $n\mid b$, so $n=1$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (lattice points on a segment: there are gcd(a,b)+1 of them, here the primitive case).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- If `gcd(a, b) = 1`, the open segment from `(0, 0)` to `(a, b)` contains no lattice point: there is no `t ∈ (0, 1) ∩ ℚ` with `t a, t b ∈ ℤ`. -/
theorem geo_primitive_segment_no_interior_lattice_point (a b x y : ℤ) (hab : Int.gcd a b = 1) (t : ℚ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : (x : ℚ) = t * a) (hy : (y : ℚ) = t * b) : False := by
  sorry

end LefebvreLemmas
