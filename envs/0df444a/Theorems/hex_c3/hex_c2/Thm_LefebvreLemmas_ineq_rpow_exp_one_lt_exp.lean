-- Prove2me | Theorems.hex_c3.hex_c2.Thm_LefebvreLemmas_ineq_rpow_exp_one_lt_exp
-- name    : LefebvreLemmas.ineq_rpow_exp_one_lt_exp
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:09.33571+00:00
-- url     : https://prove2.me/theorems/c3c2acb9-a2b0-5c30-a0ef-7f034d4e2e14
-- title:
--   Rpow e lt exp
-- statement:
--   For every real $x > 0$ with $x \ne e$,
--   $$x^{e} < e^{x}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (from log y < y - 1 for y = x/e != 1).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_rpow_exp_one_lt_exp (x : ℝ) (hx : 0 < x) (hne : x ≠ Real.exp 1) :
    x ^ Real.exp 1 < Real.exp x := by sorry

end LefebvreLemmas
