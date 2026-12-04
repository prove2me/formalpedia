-- Prove2me | Theorems.hex_b5.hex_db.Thm_LefebvreLemmas_ineq_integral_x_mul_log
-- name    : LefebvreLemmas.ineq_integral_x_mul_log
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:15.516+00:00
-- url     : https://prove2.me/theorems/b5db4456-70bb-5602-b2fa-ccfe6a46834f
-- title:
--   Integral x log
-- statement:
--   $$\int_1^{e} x \log x \, dx = \frac{e^2 + 1}{4}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (integration by parts).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_integral_x_mul_log :
    ∫ x in (1 : ℝ)..Real.exp 1, x * Real.log x = (Real.exp 1 ^ 2 + 1) / 4 := by sorry

end LefebvreLemmas
