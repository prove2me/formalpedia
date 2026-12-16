-- Prove2me | Theorems.hex_7a.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_activation_law_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_activation_law_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T00:38:48.827302+00:00
-- url     : https://prove2.me/theorems/7af8967e-051c-57a7-aaf6-35d46fdecd65
-- title:
--   Conditional failure bounds and adaptive draws for scheduler activations
-- statement:
--   Failure bounds for individual sections integrate to a joint bound. Selecting a stream using the current state preserves the product law for the unread streams.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_activation_law_specifications :
  (∀ {k : ℕ} (j : Fin (k + 1)),
    MeasurePreserving (separateActivationTape j) (activationTapeLaw (k + 1))
      (continuousTapeLaw.prod (activationTapeLaw k))) ∧
  (∀ {k : ℕ} (j : Fin (k + 1))
    (failure : Set (Fin (k + 1) → BucketTape)) (hMeas : MeasurableSet failure)
    (budget : ℝ≥0∞)
    (hSections : ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure} ≤
        budget),
    activationTapeLaw (k + 1) failure ≤ budget) ∧
  (∀ {k : ℕ}
    (failure : Fin (k + 1) → Set (Fin (k + 1) → BucketTape))
    (hMeas : ∀ j, MeasurableSet (failure j)) (budget : Fin (k + 1) → ℝ≥0∞)
    (hSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure j} ≤
        budget j),
    activationTapeLaw (k + 1) (⋃ j, failure j) ≤ ∑ j, budget j) ∧
  (MeasurePreserving (fun stream : BucketTape => (stream 0, shiftBucketTape stream))
      continuousTapeLaw (bucketUniform.prod continuousTapeLaw)) ∧
  (∀ {k : ℕ} (j : Fin (k + 1)),
    MeasurePreserving (popActivationTape j) (activationTapeLaw (k + 1))
      (bucketUniform.prod (activationTapeLaw (k + 1)))) ∧
  (∀ {k : ℕ} {State : Type*} [MeasurableSpace State]
    (historyLaw : Measure State) [SFinite historyLaw]
    (select : State → Fin (k + 1)) (hSelect : Measurable select),
    MeasurePreserving
      (fun p : State × (Fin (k + 1) → BucketTape) =>
        (p.1, popActivationTape (select p.1) p.2))
      (historyLaw.prod (activationTapeLaw (k + 1)))
      (historyLaw.prod (bucketUniform.prod (activationTapeLaw (k + 1))))) ∧
  (∀ {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State),
    MeasurePreserving (Function.uncurry advance) (μ.prod bucketUniform)
      (nextStateLaw advance μ)) ∧
  (∀ {k : ℕ} {State : Type*} [MeasurableSpace State]
    (select : State → Fin (k + 1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ],
    MeasurePreserving (bucketScheduleStep select advance) (μ.prod (activationTapeLaw (k + 1)))
      ((nextStateLaw advance μ).prod (activationTapeLaw (k + 1)))) ∧
  (∀ {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ],
    MeasurePreserving (sequentialScheduleStep advance) (μ.prod continuousTapeLaw)
      ((nextStateLaw advance μ).prod continuousTapeLaw)) := by sorry

end AdaptiveRefresh.Main.Reduction
