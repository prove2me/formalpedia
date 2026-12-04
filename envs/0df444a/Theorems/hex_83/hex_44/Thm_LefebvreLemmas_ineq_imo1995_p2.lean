-- Prove2me | Theorems.hex_83.hex_44.Thm_LefebvreLemmas_ineq_imo1995_p2
-- name    : LefebvreLemmas.ineq_imo1995_p2
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.923668+00:00
-- url     : https://prove2.me/theorems/834428ee-bb98-56d9-8978-9fd991f6f6b9
-- title:
--   Imo1995 p2
-- statement:
--   For positive reals $a, b, c$ with $abc = 1$,
--   $$\frac{1}{a^3(b+c)} + \frac{1}{b^3(c+a)} + \frac{1}{c^3(a+b)} \ge \frac{3}{2}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   International Mathematical Olympiad 1995, Problem 2.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_imo1995_p2 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) :
    3 / 2 ≤ 1 / (a ^ 3 * (b + c)) + 1 / (b ^ 3 * (c + a)) + 1 / (c ^ 3 * (a + b)) := by sorry

end LefebvreLemmas
