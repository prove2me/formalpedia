-- Prove2me | Theorems.hex_80.hex_46.Thm_Kyprianou_Ch10_LampertiRepair_encoded_killed_path_law_from_surviving_increment_measures
-- name    : Kyprianou.Ch10.LampertiRepair.encoded_killed_path_law_from_surviving_increment_measures
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:33:46.055863+00:00
-- url     : https://prove2.me/theorems/80463d24-6f63-5b8f-bacf-feeaa91ef3e7
-- title:
--   Surviving increment measures determine the whole encoded killed path law
-- statement:
--   Use the exact surviving product at each step, recover the cemetery by subtraction, and induct over chronological finite prefixes.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.encoded_killed_path_law_from_surviving_increment_measures {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U : ℝ≥0 → Ω → ℝ × ℝ) (V : ℝ≥0 → ξ → ℝ × ℝ)
    (hU : ∀ t, Measurable (U t)) (hV : ∀ t, Measurable (V t))
    (hUMark : ∀ t w, (U t w).2 = 0 ∨ U t w = (0,1))
    (hVMark : ∀ t w, (V t w).2 = 0 ∨ V t w = (0,1))
    (hStart : P.map (U 0) = Q.map (V 0))
    (μ : ℝ≥0 → Measure ℝ) (hμ : ∀ d, IsFiniteMeasure (μ d))
    (hUL : ∀ (s t : ℝ≥0), s ≤ t → ∀ (S : Finset ℝ≥0), (∀ r ∈ S, r ≤ s) →
      ∀ (B : Set (S → ℝ × ℝ)), MeasurableSet B →
      let X (w : Ω) (r : S) := U r.1 w
      let D (w : Ω) := (U t w).1 - (U s w).1
      Measure.map D (P.restrict ((X ⁻¹' B) ∩ {w | (U t w).2 = 0})) =
        P ((X ⁻¹' B) ∩ {w | (U s w).2 = 0}) • μ (t-s))
    (hVL : ∀ (s t : ℝ≥0), s ≤ t → ∀ (S : Finset ℝ≥0), (∀ r ∈ S, r ≤ s) →
      ∀ (B : Set (S → ℝ × ℝ)), MeasurableSet B →
      let X (w : ξ) (r : S) := V r.1 w
      let D (w : ξ) := (V t w).1 - (V s w).1
      Measure.map D (Q.restrict ((X ⁻¹' B) ∩ {w | (V t w).2 = 0})) =
        Q ((X ⁻¹' B) ∩ {w | (V s w).2 = 0}) • μ (t-s)) :
    P.map (fun w t => U t w) = Q.map (fun w t => V t w) := by
  sorry
