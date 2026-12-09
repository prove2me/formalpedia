-- Prove2me | Theorems.hex_cd.hex_0a.Thm_Helfgott_integral_log_sq_etaSq_le_book
-- name    : Helfgott.integral_log_sq_etaSq_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:39:24.999526+00:00
-- url     : https://prove2.me/theorems/cd0adf06-c45a-5c61-ba1a-5442166694db
-- title:
--   Logarithmic moment of the Gaussian profile is at most $3/2-3\sqrt\pi/4$
-- statement:
--   One has $\int_0^{\infty}(\log v)^2\,\eta(v)^2\,dv\le\frac32-\frac{3\sqrt\pi}{4}\approx0.1707$. Since $\log^2 v\le v+v^{-1}-2$ for $v>0$, the integral is dominated by the combination $v^5e^{-v^2}+v^3e^{-v^2}-2v^4e^{-v^2}$, whose Gamma integrals evaluate explicitly. This constant is the mass of the derivative of the critical-line Mellin transform.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherel.integral_log_sq_etaSq_le

import Mathlib
import Definitions.hex_61.hex_8b.Def_Helfgott_etaSq
open Real MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem integral_log_sq_etaSq_le_book :
    ∫ v in Set.Ioi (0 : ℝ), Real.log v ^ 2 * etaSq v ≤ 3 / 2 - 3 * √π / 4 := by sorry

end Helfgott
