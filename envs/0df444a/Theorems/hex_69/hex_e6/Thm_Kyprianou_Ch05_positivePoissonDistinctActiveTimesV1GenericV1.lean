-- Prove2me | Theorems.hex_69.hex_e6.Thm_Kyprianou_Ch05_positivePoissonDistinctActiveTimesV1GenericV1
-- name    : Kyprianou.Ch05.positivePoissonDistinctActiveTimesV1GenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:39:24.558169+00:00
-- url     : https://prove2.me/theorems/69e60d86-17df-45b8-baad-435de1728634
-- title:
--   positivePoissonDistinctActiveTimesV1GenericV1
-- statement:
--   Weighted or generic mark-space extension of the verified scalar Poisson jump construction.
-- source:
--   Kyprianou (2006), Exercise 5.4, common Poisson measure and time fibres.

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePoissonDistinctActiveTimesV1GenericV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q) :
    ∀ᵐ w ∂Q, ∀ i j : ℕ × ℕ,
      i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j := by sorry
