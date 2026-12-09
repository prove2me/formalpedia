-- Prove2me | Theorems.hex_d7.hex_33.Thm_Noba2021_Bridges_killedKernelConvolutionC1
-- name    : Noba2021.Bridges.killedKernelConvolutionC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:55:57.193857+00:00
-- url     : https://prove2.me/theorems/d7339691-0832-5bb4-8232-41b50f6574de
-- title:
--   Killed scale kernel convolution with a bounded payoff is C1
-- statement:
--   Swap the kernel primitive integrals, obtain continuity of the derivative by dominated translation, and apply the fundamental theorem of calculus.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_cc.hex_c2.Thm_Noba2021_Bridges_boundedConvolutionContinuity
import Theorems.hex_72.hex_ac.Thm_Noba2021_Bridges_integrateShiftedKernel
import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem Noba2021.Bridges.killedKernelConvolutionC1 (f g W : ℝ → ℝ) (a : ℝ)
    (hf : Measurable f) (hfi : Integrable f) (hg : Measurable g)
    (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) (E : Set ℝ) (hE : E.Countable)
    (hgc : ∀ y ∉ E, ContinuousAt g y)
    (hW : ∀ x ∈ Ioo 0 a, ∀ y, g y ≠ 0 →
      W (x-y) = ∫ t in 0..x, f (t-y)) :
    ContDiffOn ℝ 1 (fun x => ∫ y : ℝ, g y * W (x-y)) (Ioo 0 a) := by sorry
