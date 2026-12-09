-- Prove2me | Theorems.hex_c9.hex_91.Thm_Noba2021_Bridges_killedKernelExpectationRearrangement
-- name    : Noba2021.Bridges.killedKernelExpectationRearrangement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:48.080635+00:00
-- url     : https://prove2.me/theorems/c991ea09-74e7-5e46-a3b3-c88eb3349e64
-- title:
--   Killed-resolvent renewal with a bounded monotone continuation is C1
-- statement:
--   Rewrite the scale kernel integral into a scalar times the scale function minus its smoothed convolution.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_9c.hex_05.Thm_Noba2021_Bridges_finiteJumpExitC1FromResolvent
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.killedKernelExpectationRearrangement (μ : Measure ℝ) [IsProbabilityMeasure μ] (a r : ℝ) (ha : 0<a)
    (F B W : ℝ → ℝ)
    (hmon : Monotone F ∨ Antitone F) (hrange : ∀ t, F t∈Icc 0 1)
    (hB : ContDiffOn ℝ 1 B (Ioo 0 a))
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hWmon : Monotone W) (hWc : Continuous W)
    (hWneg : ∀ x ≤ 0, W x=0)
    (hR : ∀ x∈Ioo 0 a, F x=B x+r*(∫ y in Ioo (0:ℝ) a,
      (W x*W (a-y)/W a-W (x-y))*(∫ z,F (y+z) ∂μ) ∂volume)) :
    ContDiffOn ℝ 1 F (Ioo 0 a) := by sorry
