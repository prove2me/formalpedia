-- Prove2me | Theorems.hex_8e.hex_99.Thm_markedCrossingResidualFactorsFromRestartDataV8
-- name    : markedCrossingResidualFactorsFromRestartDataV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:31:29.265403+00:00
-- url     : https://prove2.me/theorems/8e99e45a-1f6d-5f83-bb8b-d861955ef824
-- title:
--   The residual mark factors from the restarted excursion data
-- statement:
--   On the selected first-crossing event, the joint law of the exponential residual and any measurable restart observation that excludes the crossing mark factors as the original exponential law times the restricted law of that observation.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Theorems.hex_2a.hex_2e.Thm_iidExponentialClockOvershootWithPathTestsV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Process.Basic
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem markedCrossingResidualFactorsFromRestartDataV8
    {Ω I E Y : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < M n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (S : Nat → Set ((Nat → NNReal) × (I → E))) (hS : ∀ n, MeasurableSet (S n))
    (s : NNReal) (residual : Ω → NNReal) (hRes : Measurable residual)
    (next : Ω → Y) (hNext : Measurable next)
    (decode : Nat → ((Nat → NNReal) × (I → E)) → Y) (hDecode : ∀ n, Measurable (decode n))
    (hR : ∀ n w, ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n →
      (∑ j ∈ Finset.range n, M j w) ≤ s → s < (∑ j ∈ Finset.range (n+1), M j w) →
      residual w = (∑ j ∈ Finset.range (n+1), M j w) - s)
    (hD : ∀ n w, ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n →
      (∑ j ∈ Finset.range n, M j w) ≤ s → s < (∑ j ∈ Finset.range (n+1), M j w) →
      next w = decode n ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w))) :
    let D (n : Nat) : Set Ω :=
      {w | ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n ∧
        (∑ j ∈ Finset.range n, M j w) ≤ s ∧ s < (∑ j ∈ Finset.range (n+1), M j w)}
    Measure.map (fun w => (residual w,next w)) (P.restrict (⋃ n, D n)) =
      ν.prod (Measure.map next (P.restrict (⋃ n, D n))) := by sorry
