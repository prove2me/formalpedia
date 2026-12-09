-- Prove2me | Theorems.hex_bf.hex_52.Thm_Noba2021_Bridges_firstPoissonJumpPreExitOccupation
-- name    : Noba2021.Bridges.firstPoissonJumpPreExitOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:24.901577+00:00
-- url     : https://prove2.me/theorems/bf52e8bd-05c6-5ad5-957d-b6058e8ad8a1
-- title:
--   Independent first positive jump contributes a discounted pre-exit occupation integral
-- statement:
--   Disintegrate the independent exponential waiting time and mark to get the rate times the original-core occupation integral at the raised discount.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e9.hex_ed.Thm_Noba2021_Bridges_exponentialClockPreExitKernel
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.firstPoissonJumpPreExitOccupation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r : ℝ) (hr : 0<r) (hq : 0≤q)
    (S : Ω → Set ℝ) (hS : ∀ ω, MeasurableSet (S ω))
    (H : Ω → ℝ → ℝ → ℝ) (hH : ∀ ω s z, H ω s z∈Icc (0:ℝ) 1)
    (hm : Measurable (fun p : Ω × (ℝ × ℝ) =>
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1)) :
    (∫ p : Ω × (ℝ × ℝ),
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1
          ∂(P.prod ((expMeasure r).prod μ))) =
      r*(∫ ω, ∫ s in Ici (0:ℝ)∩S ω,
        Real.exp (-(q+r)*s)*(∫ z,H ω s z ∂μ) ∂(volume : Measure ℝ) ∂P) := by sorry
