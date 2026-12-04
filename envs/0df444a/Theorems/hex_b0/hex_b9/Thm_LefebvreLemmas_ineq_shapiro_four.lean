-- Prove2me | Theorems.hex_b0.hex_b9.Thm_LefebvreLemmas_ineq_shapiro_four
-- name    : LefebvreLemmas.ineq_shapiro_four
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:13.497761+00:00
-- url     : https://prove2.me/theorems/b0b97127-4773-50f0-973f-433a35df0570
-- title:
--   Shapiro four
-- statement:
--   For positive reals $a, b, c, d$,
--   $$\frac{a}{b+c} + \frac{b}{c+d} + \frac{c}{d+a} + \frac{d}{a+b} \ge 2.$$
--   (Shapiro's cyclic inequality for $n = 4$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   H. S. Shapiro, Problem 4603, Amer. Math. Monthly 61 (1954), 571 (Shapiro's cyclic inequality), case n = 4.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_shapiro_four (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    2 ≤ a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b) := by sorry

end LefebvreLemmas
