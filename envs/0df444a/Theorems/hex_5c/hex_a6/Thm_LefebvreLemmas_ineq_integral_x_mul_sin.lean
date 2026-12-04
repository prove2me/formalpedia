-- Prove2me | Theorems.hex_5c.hex_a6.Thm_LefebvreLemmas_ineq_integral_x_mul_sin
-- name    : LefebvreLemmas.ineq_integral_x_mul_sin
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:15.619514+00:00
-- url     : https://prove2.me/theorems/5ca65fdc-c666-59e1-8f63-7e09a3f601d7
-- title:
--   Integral x sin
-- statement:
--   $$\int_0^{\pi} x \sin x \, dx = \pi.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (integration by parts).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_integral_x_mul_sin : ∫ x in (0 : ℝ)..Real.pi, x * Real.sin x = Real.pi := by sorry

end LefebvreLemmas
