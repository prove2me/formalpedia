-- Prove2me | Theorems.hex_51.hex_13.Thm_Kyprianou_Ch04_exercise49StoppedRectangleV7
-- name    : Kyprianou.Ch04.exercise49StoppedRectangleV7
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T21:37:53.317007+00:00
-- url     : https://prove2.me/theorems/5113aa24-b90a-5335-a925-68d796cce5e8
-- title:
--   Exercise 4.9: stopped rectangle identity (strong Markov property in rectangle form)
-- statement:
--   Strong Markov property at the stopping time tau, in rectangle form: on the event {tau finite}, the stopped deficit -X_{a} and the post-stopping increment path are independent, with the increment path distributed as the free process. This is the crux child of exercise49StoppedPathProductV7: the parent product-measure identity is exactly this rectangle identity plus pi-system assembly.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Exercise 4.9; crux child of Kyprianou.Ch04.exercise49StoppedPathProductV7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise49StoppedRectangleV7
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hmA : Measurable a) (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (A : Set ℝ) (hA : MeasurableSet A) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C) :
    (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A ∧ (fun u => X (a w + u) w - X (a w) w) ∈ C}
      = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A} * (Measure.map (fun w u => X u w) P) C := by
  sorry
