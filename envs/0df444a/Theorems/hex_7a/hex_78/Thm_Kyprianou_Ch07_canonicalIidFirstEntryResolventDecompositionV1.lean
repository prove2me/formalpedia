-- Prove2me | Theorems.hex_7a.hex_78.Thm_Kyprianou_Ch07_canonicalIidFirstEntryResolventDecompositionV1
-- name    : Kyprianou.Ch07.canonicalIidFirstEntryResolventDecompositionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:00:24.418839+00:00
-- url     : https://prove2.me/theorems/7a780ea1-e8fd-5720-90b1-1f2bb199a873
-- title:
--   Canonical IID first-entrance discounted resolvent decomposition
-- statement:
--   For a canonical IID real walk, discounted rewards split at the first entrance into a measurable set. The stopped position has a discounted subprobability law supported on that set, and the post-entrance reward is obtained by integrating the original resolvent against this law.
-- source:
--   Kyprianou (2006), Theorem 7.4; first-entrance potential proof.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch07.canonicalIidFirstEntryResolventDecompositionV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (B : Set ℝ) (hB : MeasurableSet B)
    (y : ℝ) (r : ℝ≥0∞) (hr : r ≤ 1) :
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let X (n : ℕ) (w : ℕ → ℝ) := y + ∑ i ∈ Finset.range n, w i
    let T (n : ℕ) := {w | ∀ j ≤ n, X j w ∉ B}
    let G (f : ℝ → ℝ≥0∞) (z : ℝ) :=
      ∑' m : ℕ, r^m * ∫⁻ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
    ∃ κ : Measure ℝ, κ univ ≤ 1 ∧ κ Bᶜ=0 ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f →
        G f y = (∑' n : ℕ, r^n * ∫⁻ w in T n, f (X n w) ∂P) + ∫⁻ z, G f z ∂κ := by
  sorry
