-- Prove2me | Theorems.hex_8f.hex_59.Thm_admissibleMaximumClockTransfersToReferenceFiltrationUnderScaleV1
-- name    : admissibleMaximumClockTransfersToReferenceFiltrationUnderScaleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:21:59.481853+00:00
-- url     : https://prove2.me/theorems/8f59e44c-0815-5ac4-94d6-6769f15285ed
-- title:
--   A scaled admissible maximum clock is admissible for the complete reference filtration
-- statement:
--   If two admissible local-time clocks on the same path agree up to a deterministic scale simultaneously at all times, the given clock is also admissible for the complete filtration of the reference clock.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem admissibleMaximumClockTransfersToReferenceFiltrationUnderScaleV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L L₀ : NNReal → Ω → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hL₀ : IsAdmissibleLocalTimeAtMaximum P G X L₀)
    (hGComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (G t) A)
    (c : NNReal) (hScale : ∀ᵐ w ∂P, ∀ (t : NNReal), L t w = c*L₀ t w) :
    IsAdmissibleLocalTimeAtMaximum P G X L := by sorry
