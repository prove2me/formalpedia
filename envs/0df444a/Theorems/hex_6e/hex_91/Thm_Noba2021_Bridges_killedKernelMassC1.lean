-- Prove2me | Theorems.hex_6e.hex_91.Thm_Noba2021_Bridges_killedKernelMassC1
-- name    : Noba2021.Bridges.killedKernelMassC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:15.03116+00:00
-- url     : https://prove2.me/theorems/6e91adf9-af96-573f-a724-f635c0791ea3
-- title:
--   The total discounted mass of the killed scale resolvent is C1
-- statement:
--   The shifted second term is simply the primitive of the scale function because it vanishes on the negative half-line.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.killedKernelMassC1 (a : ℝ) (ha : 0<a) (W : ℝ → ℝ)
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hc : Continuous W)
    (h0 : ∀ x≤0, W x=0) :
    ContDiffOn ℝ 1
      (fun x => ∫ y in Ioo (0:ℝ) a, W x*W (a-y)/W a-W (x-y) ∂volume) (Ioo 0 a) := by sorry
