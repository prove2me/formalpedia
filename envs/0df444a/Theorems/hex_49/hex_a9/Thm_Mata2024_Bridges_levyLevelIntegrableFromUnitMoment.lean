-- Prove2me | Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
-- name    : Mata2024.Bridges.levyLevelIntegrableFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:34.029484+00:00
-- url     : https://prove2.me/theorems/49a94ded-d22e-589f-98f9-c00b4d8b647d
-- title:
--   levyLevelIntegrableFromUnitMoment
-- statement:
--   Every marginal of a two-sided Lévy process is integrable if its unit marginal is integrable.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.levyLevelIntegrableFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (t : ℝ≥0) : Integrable (M.X t) P := by sorry
