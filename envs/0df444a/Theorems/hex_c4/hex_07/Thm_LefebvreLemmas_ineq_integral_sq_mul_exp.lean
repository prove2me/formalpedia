-- Prove2me | Theorems.hex_c4.hex_07.Thm_LefebvreLemmas_ineq_integral_sq_mul_exp
-- name    : LefebvreLemmas.ineq_integral_sq_mul_exp
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:15.458597+00:00
-- url     : https://prove2.me/theorems/c407f6fc-a8f9-5161-a991-604b33772de7
-- title:
--   Integral sq exp
-- statement:
--   $$\int_0^1 x^2 e^{x}\,dx = e - 2.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (integration by parts).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_integral_sq_mul_exp : ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp x = Real.exp 1 - 2 := by sorry

end LefebvreLemmas
