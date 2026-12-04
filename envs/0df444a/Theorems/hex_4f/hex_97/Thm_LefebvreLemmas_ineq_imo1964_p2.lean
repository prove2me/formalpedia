-- Prove2me | Theorems.hex_4f.hex_97.Thm_LefebvreLemmas_ineq_imo1964_p2
-- name    : LefebvreLemmas.ineq_imo1964_p2
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.191625+00:00
-- url     : https://prove2.me/theorems/4f97313d-4e64-5837-b6bc-de15e18dcd52
-- title:
--   Imo1964 p2
-- statement:
--   For positive reals $a, b, c$,
--   $$a^2(b+c-a) + b^2(c+a-b) + c^2(a+b-c) \le 3abc.$$
--   (Stated at the IMO for the sides of a triangle; it holds for all positive reals.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   International Mathematical Olympiad 1964, Problem 2 (generalised from triangle sides to all positive reals).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_imo1964_p2 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ 2 * (b + c - a) + b ^ 2 * (c + a - b) + c ^ 2 * (a + b - c) ≤ 3 * a * b * c := by sorry

end LefebvreLemmas
