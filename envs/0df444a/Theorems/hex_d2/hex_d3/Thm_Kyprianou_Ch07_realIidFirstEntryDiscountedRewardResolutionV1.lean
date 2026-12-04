-- Prove2me | Theorems.hex_d2.hex_d3.Thm_Kyprianou_Ch07_realIidFirstEntryDiscountedRewardResolutionV1
-- name    : Kyprianou.Ch07.realIidFirstEntryDiscountedRewardResolutionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:06:34.171868+00:00
-- url     : https://prove2.me/theorems/d2d3b140-7acd-56f1-9157-92c5a530aa7d
-- title:
--   The discounted first-entrance resolvent identity for bounded real rewards
-- statement:
--   For a bounded nonnegative real test supported in the first-entrance target set, the stopped discounted subprobability resolves the potential at the start. The origin potential splits into the taboo reward and the integral of the translated potential against the same stopped measure.
-- source:
--   Kyprianou (2006), Theorem 7.4; ordinary-integral first-entrance identity.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch07.realIidFirstEntryDiscountedRewardResolutionV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (B : Set ℝ) (hB : MeasurableSet B)
    (f : ℝ → ℝ) (hf : Measurable f) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ z, 0 ≤ f z ∧ f z ≤ L)
    (hS : ∀ z ∉ B, f z = 0) (y r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let X (n : ℕ) (w : ℕ → ℝ) := ∑ i ∈ Finset.range n,w i
    let T (n : ℕ) := {w | ∀ j ≤ n, y+X j w ∉ B}
    let G (z : ℝ) :=
      ∑' n : ℕ, r^n * ∫ v : Fin n → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
    let V := ∑' n : ℕ, r^n * ∫ w in T n, f (X n w) ∂P
    ∃ κ : Measure ℝ, κ univ ≤ 1 ∧ κ Bᶜ = 0 ∧
      Integrable G κ ∧ Integrable (fun z => G (z-y)) κ ∧
      G y = ∫ z, G z ∂κ ∧ G 0 = V + ∫ z, G (z-y) ∂κ := by
  sorry
