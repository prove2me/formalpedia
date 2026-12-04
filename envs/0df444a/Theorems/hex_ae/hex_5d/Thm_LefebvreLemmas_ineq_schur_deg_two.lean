-- Prove2me | Theorems.hex_ae.hex_5d.Thm_LefebvreLemmas_ineq_schur_deg_two
-- name    : LefebvreLemmas.ineq_schur_deg_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:10.030209+00:00
-- url     : https://prove2.me/theorems/ae5d7435-de1a-5b92-bf58-003b10f2aa50
-- title:
--   Schur deg two
-- statement:
--   For all reals $a, b, c$,
--   $$a^2(a-b)(a-c) + b^2(b-a)(b-c) + c^2(c-a)(c-b) \ge 0.$$
--   (Schur's inequality with exponent $t = 2$, valid for all reals.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Schur's inequality, case t = 2 (I. Schur). Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_schur_deg_two (a b c : ℝ) :
    0 ≤ a ^ 2 * (a - b) * (a - c) + b ^ 2 * (b - a) * (b - c) + c ^ 2 * (c - a) * (c - b) := by sorry

end LefebvreLemmas
