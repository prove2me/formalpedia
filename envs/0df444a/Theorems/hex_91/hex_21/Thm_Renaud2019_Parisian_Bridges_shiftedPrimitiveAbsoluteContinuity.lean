-- Prove2me | Theorems.hex_91.hex_21.Thm_Renaud2019_Parisian_Bridges_shiftedPrimitiveAbsoluteContinuity
-- name    : Renaud2019.Parisian.Bridges.shiftedPrimitiveAbsoluteContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:54.585008+00:00
-- url     : https://prove2.me/theorems/9121195c-3527-50c3-a009-ab8b7d4aa32f
-- title:
--   Translated integral primitives are locally absolutely continuous
-- statement:
--   Split each translated scale primitive at its starting point and invoke the absolutely continuous primitive theorem with the translated integrand.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
noncomputable section
set_option autoImplicit false

/-- A function represented on the nonnegative axis by a locally integrable
primitive remains absolutely continuous on compact nonnegative intervals
under any nonnegative translation. -/

theorem Renaud2019.Parisian.Bridges.shiftedPrimitiveAbsoluteContinuity (W J : ℝ → ℝ) (d k x : ℝ) (hd : d ≠ 0) (hx : 0 ≤ x)
    (hJ : ∀ b > 0, IntervalIntegrable J volume 0 b)
    (hW : ∀ b ≥ 0, d*W b = k+∫ u in (0 : ℝ)..b, J u) :
    ∀ b ≥ (0 : ℝ), AbsolutelyContinuousOnInterval (fun y => W (x+y)) 0 b := by sorry
