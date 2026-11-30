-- Prove2me | Theorems.hex_a1.hex_e7.Thm_Kyprianou_Ch05_positivePoissonActivePieceNonzeroV1GenericV1
-- name    : Kyprianou.Ch05.positivePoissonActivePieceNonzeroV1GenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:42:34.279132+00:00
-- url     : https://prove2.me/theorems/a1e7b207-0055-4cb7-a1a5-991a810626e5
-- title:
--   positivePoissonActivePieceNonzeroV1GenericV1
-- statement:
--   Weighted or generic mark-space extension of the verified scalar Poisson jump construction.
-- source:
--   Kyprianou (2006), Exercise 5.4, common Poisson measure and time fibres.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePoissonActivePieceNonzeroV1GenericV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q) :
    ∀ᵐ w ∂Q, ∀ k n : ℕ, n < K k w →
      ((volume : Measure ℝ).prod Pi) (prmPiece ((volume : Measure ℝ).prod Pi) k) ≠ 0 := by sorry
