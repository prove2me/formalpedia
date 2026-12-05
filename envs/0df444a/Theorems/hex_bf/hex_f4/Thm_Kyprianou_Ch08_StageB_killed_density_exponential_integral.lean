-- Prove2me | Theorems.hex_bf.hex_f4.Thm_Kyprianou_Ch08_StageB_killed_density_exponential_integral
-- name    : Kyprianou.Ch08.StageB.killed_density_exponential_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:38:26.589871+00:00
-- url     : https://prove2.me/theorems/bff4f38d-b11f-51c2-88b1-f19c16d060a7
-- title:
--   Integrate an exponential reward against a killed interval scale density
-- statement:
--   For a nonnegative killed density on a bounded interval, the exponential reward is integrable and its expectation is the corresponding explicit interval integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.killed_density_exponential_integral (W : ℝ → ℝ) (θ r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hWm : Monotone W) (hWn : 0 ≤ W)
    (hDn : ∀ y ∈ Icc (0 : ℝ) b, 0 ≤ killedIntervalDensity W b r y)
    (U : Measure ℝ) (hU : U = (volume.restrict (Icc (0 : ℝ) b)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W b r y))) :
    Integrable (fun y => Real.exp (θ*y)) U ∧
      (∫ y, Real.exp (θ*y) ∂U) = ∫ y in (0 : ℝ)..b, Real.exp (θ*y) * killedIntervalDensity W b r y := by sorry
