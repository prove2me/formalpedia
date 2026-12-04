-- Prove2me | Theorems.hex_7f.hex_6a.Thm_Kyprianou_Ch07_iidCompactTestFirstEntryForcesSymmetricDivergenceV1
-- name    : Kyprianou.Ch07.iidCompactTestFirstEntryForcesSymmetricDivergenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:23:00.511581+00:00
-- url     : https://prove2.me/theorems/7f6aa8a5-f0ca-52bb-a944-322bda515704
-- title:
--   A compact positive IID test with divergent potential has unbounded symmetric differences
-- statement:
--   If the discounted potential of a nonnegative bounded compactly supported test for a real iid walk diverges at zero yet has bounded increments under compact displacements, its symmetric translated potential differences exceed every bound for some fixed translation as discounts approach one.
-- source:
--   Kyprianou (2006), Theorem 7.4; Port–Stone first-entrance potential growth.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch07.iidCompactTestFirstEntryForcesSymmetricDivergenceV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : Measurable f) (hF : ∀ z, 0 ≤ f z ∧ f z ≤ L)
    (hS : ∀ z ∉ Icc (-a) a, f z = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1)) :
    let G (n : ℕ) (z : ℝ) :=
      ∑' m : ℕ, r n ^ m * ∫ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
    Tendsto (fun n => G n 0) atTop atTop →
      (∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n x h, |h| ≤ K → |G n (x+h)-G n x| ≤ C) →
      ∀ C : ℝ, ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, C < 2*G n 0-G n (j:ℝ)-G n (-(j:ℝ)) := by
  sorry
