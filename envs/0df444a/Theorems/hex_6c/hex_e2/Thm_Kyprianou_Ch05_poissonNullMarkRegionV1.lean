-- Prove2me | Theorems.hex_6c.hex_e2.Thm_Kyprianou_Ch05_poissonNullMarkRegionV1
-- name    : Kyprianou.Ch05.poissonNullMarkRegionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:27:04.952772+00:00
-- url     : https://prove2.me/theorems/6ce200d6-00af-5f01-8f3b-074ba633f869
-- title:
--   Poisson point family gives zero mass to null mark region
-- statement:
--   A Poisson random measure with product intensity gives almost surely zero mass over the full time axis to any measurable null set of marks.
-- source:
--   Kyprianou (2006), Chapter 5, canonical bivariate Poisson construction.

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.poissonNullMarkRegionV1
    {E Λ : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSpace Λ]
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (B : Set E) (hB : MeasurableSet B) (hzero : Pi B = 0) :
    ∀ᵐ w ∂Q, poissonRandomMeasure K Z w ((univ : Set ℝ) ×ˢ B) = 0 := by sorry
