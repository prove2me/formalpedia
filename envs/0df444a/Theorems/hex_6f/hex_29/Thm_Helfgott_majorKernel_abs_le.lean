-- Prove2me | Theorems.hex_6f.hex_29.Thm_Helfgott_majorKernel_abs_le
-- name    : Helfgott.majorKernel_abs_le
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T13:25:19.550885+00:00
-- url     : https://prove2.me/theorems/6f294b7c-14de-5b63-9197-89e7f35f2e54
-- title:
--   Polynomial times exponential bound for the base major-arc kernel
-- statement:
--   The base kernel h(u)=u^2(2-u)^3e^{u-1/2}, supported on [0,2], satisfies |h(u)| <= 6 u^2 for every real u. This crude polynomial-times-exponential bound is the first link in the Gaussian-decay chain for the smoothing eta_plus.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/Helfgott/Decay.lean:150 abs_hBase_le

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings

namespace Helfgott

theorem majorKernel_abs_le (u : ℝ) : |majorKernel u| ≤ 6 * u ^ 2 := by sorry

end Helfgott
