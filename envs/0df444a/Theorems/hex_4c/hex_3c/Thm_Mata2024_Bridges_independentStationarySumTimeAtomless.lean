-- Prove2me | Theorems.hex_4c.hex_3c.Thm_Mata2024_Bridges_independentStationarySumTimeAtomless
-- name    : Mata2024.Bridges.independentStationarySumTimeAtomless
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:57:20.601041+00:00
-- url     : https://prove2.me/theorems/4c3c5c55-769d-596a-b129-ffa9d39e1f7f
-- title:
--   IndependentStationarySumTimeAtomless
-- statement:
--   Combine independence and the stationary law of the future functional with time-atomlessness of the present.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.independentStationarySumTimeAtomless {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T) [SFinite μ]
    (X Y : Ω×T→ℝ) (hmX : Measurable X) (hmY : Measurable Y)
    (J : Measure ℝ) [IsProbabilityMeasure J]
    (hJ : ∀ t, P.map (fun ω => Y (ω,t))=J)
    (hI : ∀ t, (fun ω => X (ω,t)) ⟂ᵢ[P] (fun ω => Y (ω,t)))
    (hX : ∀ a : ℝ, ∀ᵐ t ∂μ, P {ω | X (ω,t)=a}=0) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, X (ω,t)+Y (ω,t)≠a := by sorry
