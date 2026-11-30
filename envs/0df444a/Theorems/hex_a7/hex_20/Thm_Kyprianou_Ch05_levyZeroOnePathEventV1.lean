-- Prove2me | Theorems.hex_a7.hex_20.Thm_Kyprianou_Ch05_levyZeroOnePathEventV1
-- name    : Kyprianou.Ch05.levyZeroOnePathEventV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:45:54.585645+00:00
-- url     : https://prove2.me/theorems/a7201ebb-7e09-5db1-94de-4451006923a4
-- title:
--   A time-zero event with a measurable whole-path representative has probability zero or one by the deterministic restricted path law.
-- statement:
--   A time-zero event with a measurable whole-path representative has probability zero or one by the deterministic restricted path law.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Data.ENNReal.Operations
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyZeroOnePathEventV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (B : Set Ω) (hB : MeasurableSet[F 0] B)
    (C : Set (ℝ≥0 → ℝ)) (hC : MeasurableSet C)
    (he : ∀ᵐ w ∂P, w ∈ B ↔ (fun t => X t w) ∈ C) :
    P B = 0 ∨ P B = 1 := by sorry
