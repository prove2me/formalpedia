-- Prove2me | Theorems.hex_d2.hex_19.Thm_Kyprianou_Ch05_stoppedStateFutureProductFromRestrictedLawV1
-- name    : Kyprianou.Ch05.stoppedStateFutureProductFromRestrictedLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:40:36.986062+00:00
-- url     : https://prove2.me/theorems/d21998a4-ea40-4c82-896f-ba6805405b83
-- title:
--   Stopped state and future product law from restricted future laws
-- statement:
--   A restricted future law with scalar mass on each measurable stopped-state fibre determines the joint state/future law on rectangles, hence everywhere by product measure uniqueness.
-- source:
--   Kyprianou (2006), Theorem 3.1; application of strong Markov property to hitting payoffs

import Mathlib
open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stoppedStateFutureProductFromRestrictedLawV1
    {Ω E F : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure F) [IsProbabilityMeasure ν]
    (H : Ω → E) (Y : Ω → F)
    (hH : AEMeasurable H μ) (hY : AEMeasurable Y μ)
    (hLaw : ∀ A : Set E, MeasurableSet A →
      Measure.map Y (μ.restrict (H ⁻¹' A)) = μ (H ⁻¹' A) • ν) :
    Measure.map (fun ω => (H ω, Y ω)) μ = (Measure.map H μ).prod ν := by sorry
