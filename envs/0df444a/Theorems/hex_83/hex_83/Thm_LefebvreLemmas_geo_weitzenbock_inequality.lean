-- Prove2me | Theorems.hex_83.hex_83.Thm_LefebvreLemmas_geo_weitzenbock_inequality
-- name    : LefebvreLemmas.geo_weitzenbock_inequality
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:34.979311+00:00
-- url     : https://prove2.me/theorems/8383f798-7c56-5d5d-b137-b9801d6ddd86
-- title:
--   Weitzenbock inequality
-- statement:
--   For any points $A,B,C\in\mathbb R^2$, with $a=|BC|$, $b=|CA|$, $c=|AB|$ and $S=\tfrac12\,|\det(B-A,\,C-A)|$ the area of triangle $ABC$,
--   $$a^2+b^2+c^2\ge 4\sqrt3\,S,$$
--   with equality exactly for equilateral (or fully degenerate) triangles.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   R. Weitzenböck, Über eine Ungleichung in der Dreiecksgeometrie, Math. Z. 5 (1919) (cited from memory); IMO 1961 Problem 2.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Weitzenböck's inequality: for a triangle `ABC` in `ℝ²` with sides `a, b, c` and area `S = |det(B - A, C - A)| / 2`, `a² + b² + c² ≥ 4√3 S` (stated as `2√3 |det| ≤ a² + b² + c²`). -/
theorem geo_weitzenbock_inequality (A B C : ℝ × ℝ) :
    2 * Real.sqrt 3 * |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| ≤
      ((B.1 - C.1) ^ 2 + (B.2 - C.2) ^ 2) + ((C.1 - A.1) ^ 2 + (C.2 - A.2) ^ 2) +
        ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) := by
  sorry

end LefebvreLemmas
