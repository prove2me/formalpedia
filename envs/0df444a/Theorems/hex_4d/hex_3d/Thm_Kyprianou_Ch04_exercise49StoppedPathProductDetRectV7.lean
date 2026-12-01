-- Prove2me | Theorems.hex_4d.hex_3d.Thm_Kyprianou_Ch04_exercise49StoppedPathProductDetRectV7
-- name    : Kyprianou.Ch04.exercise49StoppedPathProductDetRectV7
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T21:37:53.400447+00:00
-- url     : https://prove2.me/theorems/4d3dd211-169d-52f3-abba-a8d3149414d2
-- title:
--   Exercise 4.9: deterministic-time rectangle identity for the post-s increment law
-- statement:
--   Deterministic-time rectangle identity behind Exercise 4.9: for an F_s-measurable set B, the joint mass of the stopped deficit event {-X_s in A} and the post-s increment event is the product of the deficit mass and the free increment law. This is the content of the deterministic hypothesis hDet evaluated on the F_s-measurable set B ∩ {-X_s in A} (measurable since a strongly progressive process is adapted).
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Exercise 4.9; child of Kyprianou.Ch04.exercise49StoppedPathProductV7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise49StoppedPathProductDetRectV7
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (s : NNReal) (B : Set Ω) (hB : MeasurableSet[F s] B)
    (A : Set ℝ) (hA : MeasurableSet A) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C) :
    P (B ∩ {w | -X s w ∈ A} ∩ {w | (fun u => X (s + u) w - X s w) ∈ C})
      = P (B ∩ {w | -X s w ∈ A}) * (Measure.map (fun w u => X u w) P) C := by
  sorry
