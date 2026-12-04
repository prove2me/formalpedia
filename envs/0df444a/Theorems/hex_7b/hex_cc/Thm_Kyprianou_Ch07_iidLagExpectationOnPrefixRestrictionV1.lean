-- Prove2me | Theorems.hex_7b.hex_cc.Thm_Kyprianou_Ch07_iidLagExpectationOnPrefixRestrictionV1
-- name    : Kyprianou.Ch07.iidLagExpectationOnPrefixRestrictionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:50:11.502301+00:00
-- url     : https://prove2.me/theorems/7bcc151f-528a-50e8-862a-b45877417e1d
-- title:
--   Prefix restriction preserves the subsequent IID lag law
-- statement:
--   Restricting the infinite iid product law to an event determined by the first k increments leaves the lag block independent and identically distributed. Consequently its conditional reward integrates against the pushed-forward prefix position law.
-- source:
--   Kyprianou (2006), Theorem 7.4; first-entry potential calculation.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.iidLagExpectationOnPrefixRestrictionV1 (M : Measure ℝ) [IsProbabilityMeasure M]
    (k m : ℕ) (A : Set (Fin k → ℝ)) (hA : MeasurableSet A) (y : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let I (w : ℕ → ℝ) (i : Fin k) := w i
    let Z (w : ℕ → ℝ) := y+∑ i ∈ Finset.range k, w i
    (∫⁻ w in I ⁻¹' A, f (y+∑ i ∈ Finset.range (k+m), w i) ∂P) =
      ∫⁻ z : ℝ, (∫⁻ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M))
        ∂(Measure.map Z (P.restrict (I ⁻¹' A))) := by
  sorry
