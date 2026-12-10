-- Prove2me | Theorems.hex_da.hex_36.Thm_Mata2024_Bridges_firstPoissonJumpSignedOccupation
-- name    : Mata2024.Bridges.firstPoissonJumpSignedOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:20:18.648019+00:00
-- url     : https://prove2.me/theorems/da36b04d-9fcc-543d-b999-ee973d23411b
-- title:
--   FirstPoissonJumpSignedOccupation
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_e9.hex_ed.Thm_Noba2021_Bridges_exponentialClockPreExitKernel
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.firstPoissonJumpSignedOccupation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r C : ℝ) (hr : 0<r) (hq : 0≤q) (hC : 0≤C)
    (S : Ω → Set ℝ) (hS : ∀ ω, MeasurableSet (S ω))
    (H : Ω → ℝ → ℝ → ℝ) (hH : ∀ ω s z, ‖H ω s z‖≤C)
    (hm : Measurable (fun p : Ω × (ℝ × ℝ) =>
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1)) :
    (∫ p : Ω × (ℝ × ℝ),
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1
          ∂(P.prod ((expMeasure r).prod μ))) =
      r*(∫ ω, ∫ s in Ici (0:ℝ)∩S ω,
        Real.exp (-(q+r)*s)*(∫ z,H ω s z ∂μ) ∂(volume : Measure ℝ) ∂P) := by sorry
