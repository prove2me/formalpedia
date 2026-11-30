-- Prove2me | Theorems.hex_6d.hex_b8.Thm_Kyprianou_Ch04_nestedPoissonRegionFiltrationV1
-- name    : Kyprianou.Ch04.nestedPoissonRegionFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:37:35.924797+00:00
-- url     : https://prove2.me/theorems/6db8854e-4cf7-490d-a7f3-e0055fe9a163
-- title:
--   nestedPoissonRegionFiltrationV1
-- statement:
--   The evaluation sigma fields of an increasing sequence of regions constitute a filtration.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open LevyStochCalc.Poisson MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch04.nestedPoissonRegionFiltrationV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (R : ℕ → Set (ℝ × ℝ)) (hR : Monotone R) :
    ∃ F : Filtration ℕ inferInstance, ∀ i,
      F i = ⨆ C ∈ {C : Set (ℝ × ℝ) | C ⊆ R i ∧ MeasurableSet C},
        MeasurableSpace.comap (fun w => N.N w C) inferInstance := by
  sorry
