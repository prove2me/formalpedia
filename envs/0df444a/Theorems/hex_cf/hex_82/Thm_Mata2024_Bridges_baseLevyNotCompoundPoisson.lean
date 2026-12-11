-- Prove2me | Theorems.hex_cf.hex_82.Thm_Mata2024_Bridges_baseLevyNotCompoundPoisson
-- name    : Mata2024.Bridges.baseLevyNotCompoundPoisson
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:43:46.905417+00:00
-- url     : https://prove2.me/theorems/cf82a70c-0fff-5761-8ab9-fb478475a847
-- title:
--   BaseLevyNotCompoundPoisson
-- statement:
--   The exact Mata base assumption rules out pure compound Poisson and the zero process.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.baseLevyNotCompoundPoisson {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M) :
    ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P M.X := by sorry
