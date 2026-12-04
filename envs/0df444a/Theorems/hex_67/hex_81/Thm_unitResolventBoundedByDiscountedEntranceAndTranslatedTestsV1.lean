-- Prove2me | Theorems.hex_67.hex_81.Thm_unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1
-- name    : unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:32:22.065546+00:00
-- url     : https://prove2.me/theorems/67817102-2978-5f50-a095-22da41794505
-- title:
--   Discounted resolvent bounds from stopped future path tests
-- statement:
--   Under the finite stopping-time and restarted path product law, lower and upper translated test inclusions give lower and upper bounds for exponential-clock occupation probabilities. For the upper bound, no contact may precede the selected entrance time.
-- source:
--   Kyprianou (2006), Chapters 3 and 7, proof of point hitting and the resolvent test.

import Mathlib
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (M : Measure ℝ)
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1)
    (S : Ω → NNReal) (hS : Measurable S) (A : Set Ω) (hA : MeasurableSet A)
    (hLaw : (P.restrict A).map (fun w => (S w,fun u => X (S w+u) w-X (S w) w)) =
      ((P.restrict A).map S).prod (P.map (fun w u => X u w)))
    (B D L : Set ℝ) (hB : MeasurableSet B) (hD : MeasurableSet D) (hL : MeasurableSet L)
    (hShiftLower : ∀ᵐ w ∂P.restrict A, ∀ u,
      X (S w+u) w-X (S w) w ∈ L → X (S w+u) w ∈ B)
    (hShiftUpper : ∀ᵐ w ∂P.restrict A, ∀ u,
      X (S w+u) w ∈ B → X (S w+u) w-X (S w) w ∈ D) :
    let d := ∫⁻ w, ENNReal.ofReal (Real.exp (-((S w:NNReal):ℝ))) ∂P.restrict A
    d * M L ≤ M B ∧
      ((∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) → M B ≤ d * M D) := by sorry
