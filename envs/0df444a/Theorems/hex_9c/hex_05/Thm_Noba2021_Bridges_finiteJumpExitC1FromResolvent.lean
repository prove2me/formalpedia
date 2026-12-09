-- Prove2me | Theorems.hex_9c.hex_05.Thm_Noba2021_Bridges_finiteJumpExitC1FromResolvent
-- name    : Noba2021.Bridges.finiteJumpExitC1FromResolvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:07:48.255149+00:00
-- url     : https://prove2.me/theorems/9c05e20a-7788-54da-a992-99b8c0df0fe2
-- title:
--   Finite one-sided jump perturbation preserves C1 exit regularity in the killed resolvent formula
-- statement:
--   The unperturbed exit and scale term are C1; the bounded averaged payoff is smoothed by the killed scale convolution.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_d7.hex_33.Thm_Noba2021_Bridges_killedKernelConvolutionC1
import Theorems.hex_73.hex_df.Thm_Noba2021_Bridges_scaleKernelPrimitive
import Theorems.hex_6e.hex_99.Thm_Noba2021_Bridges_finiteJumpAveragedPayoff
import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem Noba2021.Bridges.finiteJumpExitC1FromResolvent (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b r : ℝ) (ha : 0 < a)
    (F B W : ℝ → ℝ)
    (hmon : Monotone F ∨ Antitone F) (hrange : ∀ t, F t ∈ Icc 0 1)
    (hB : ContDiffOn ℝ 1 B (Ioo 0 a))
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hWmon : Monotone W) (hWc : Continuous W)
    (hWneg : ∀ x ≤ 0, W x = 0)
    (hR : ∀ x ∈ Ioo 0 a, F x = B x+b*W x -
      r*(∫ y : ℝ, ((Ioo 0 a).indicator (fun z => ∫ u, F (z+u) ∂μ) y)*W (x-y))) :
    ContDiffOn ℝ 1 F (Ioo 0 a) := by sorry
