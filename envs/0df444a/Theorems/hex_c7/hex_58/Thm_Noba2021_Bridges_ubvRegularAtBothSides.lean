-- Prove2me | Theorems.hex_c7.hex_58.Thm_Noba2021_Bridges_ubvRegularAtBothSides
-- name    : Noba2021.Bridges.ubvRegularAtBothSides
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:02:47.327306+00:00
-- url     : https://prove2.me/theorems/c758931c-a1d9-506b-bb74-7e757e0f8ac4
-- title:
--   Unbounded variation gives regularity on both sides
-- statement:
--   Apply Chapter 6 to the process and its reflection after ruling out compound Poisson.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_20.hex_ce.Thm_Noba2021_Bridges_negatedRealLevyProcess
import Theorems.hex_67.hex_7c.Thm_Noba2021_Bridges_negatedLevyTriplet
import Theorems.hex_f5.hex_0b.Thm_Noba2021_Bridges_boundedAtomDeficitImpliesBV
import Theorems.hex_83.hex_56.Thm_Noba2021_Bridges_compoundPoissonProbabilityNonzeroBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.ubvRegularAtBothSides {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) :
    IsRegularFor P M.X 0 (Ioi 0) ∧ IsRegularFor P (fun t ω => -M.X t ω) 0 (Ioi 0) := by sorry
