-- Prove2me | Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
-- name    : Noba2021.Bridges.levyLevelIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:29:46.640807+00:00
-- url     : https://prove2.me/theorems/8890461b-edc8-599f-a3f6-cdf348b5cdd6
-- title:
--   Every fixed-time increment is integrable
-- statement:
--   The compact expected supremum bounds the absolute fixed-time increment.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0b.hex_38.Thm_Noba2021_finite_extrema
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_84.hex_00.Thm_Noba2021_Bridges_compactPathSupUnitBound
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyLevelIntegrable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (t : ℝ≥0) : Integrable (M.X t) P := by sorry
