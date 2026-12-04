-- Prove2me | Theorems.hex_9d.hex_5a.Thm_LefebvreLemmas_ineq_integral_exp_mul_sin
-- name    : LefebvreLemmas.ineq_integral_exp_mul_sin
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.930417+00:00
-- url     : https://prove2.me/theorems/9d5ac83d-6cee-5137-b08b-84c7a8899b5d
-- title:
--   Integral exp sin
-- statement:
--   $$\int_0^{\pi/2} e^{x}\sin x\,dx = \frac{e^{\pi/2} + 1}{2}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (integration by parts twice).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_integral_exp_mul_sin :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp x * Real.sin x = (Real.exp (Real.pi / 2) + 1) / 2 := by sorry

end LefebvreLemmas
