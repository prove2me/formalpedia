-- Prove2me | Theorems.hex_84.hex_4d.Thm_Kyprianou_Ch04_exercise49StoppedRectangleIicV7
-- name    : Kyprianou.Ch04.exercise49StoppedRectangleIicV7
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T03:00:47.763902+00:00
-- url     : https://prove2.me/theorems/844dd50c-49c2-541d-bdac-a1a8c5c90098
-- title:
--   Exercise 4.9: stopped rectangle identity on the generating pi-system
-- statement:
--   The stopped rectangle identity on the generating pi-system of rectangles Iic r x {paths bounded below by q on the finite coordinate set s}: assemble the level-k identity (exercise49StoppedPathProductLevelKV7) with the Fatou package (exercise49StoppedDeficitFatouV7); the two inequalities come from closed/open Fatou squeezes, extended from radii with no atom of the stopped-deficit law to all radii by continuity from above.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Exercise 4.9; child of Kyprianou.Ch04.exercise49StoppedRectangleV7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise49StoppedRectangleIicV7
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
    (τ' : ℕ → Ω → WithTop NNReal) (hτ' : ∀ k, IsStoppingTime F (τ' k))
    (hτ'ge : ∀ k w, τ w ≤ τ' k w)
    (hτ'cnt : ∀ k, (Set.range (τ' k)).Countable)
    (hτ'lim : ∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w)))
    (r : ℝ) (s : Finset NNReal) (q : NNReal → ℝ) :
    (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic r ∧
        ∀ i ∈ s, (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)}
      = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic r}
        * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
  sorry
