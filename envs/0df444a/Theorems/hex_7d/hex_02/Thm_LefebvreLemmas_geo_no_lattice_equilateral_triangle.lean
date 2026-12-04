-- Prove2me | Theorems.hex_7d.hex_02.Thm_LefebvreLemmas_geo_no_lattice_equilateral_triangle
-- name    : LefebvreLemmas.geo_no_lattice_equilateral_triangle
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:14.200737+00:00
-- url     : https://prove2.me/theorems/7d02c611-0573-56ef-bdef-3a7528973aee
-- title:
--   No lattice equilateral triangle
-- statement:
--   Let $a,b,c\in\mathbb Z^2$ with $a\neq b$. Then it is impossible that
--   $$|ab|^2=|bc|^2=|ca|^2 .$$
--   That is, the square lattice contains no equilateral triangle. (Otherwise $c^2=3D^2$ with integers $c$, $D\ne0$, contradicting the irrationality of $\sqrt3$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- There is no non-degenerate equilateral triangle with vertices in `ℤ²`: if three lattice points have pairwise equal squared distances, they coincide. -/
theorem geo_no_lattice_equilateral_triangle (a b c : ℤ × ℤ) (hab : a ≠ b)
    (h1 : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2)
    (h2 : (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) : False := by
  sorry

end LefebvreLemmas
