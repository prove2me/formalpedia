-- Prove2me | Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
-- name    : Noba2021.Bridges.levyMeasureSigmaFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:45:45.202189+00:00
-- url     : https://prove2.me/theorems/51e1c41f-2dba-5d04-98cf-72717231ae8e
-- title:
--   Lévy measure is sigma-finite
-- statement:
--   Annular exclusions of zero have finite measure and the singleton zero has zero mass.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyMeasureSigmaFinite (μ : Measure ℝ) (hν : IsLevyMeasure μ) : SigmaFinite μ := by sorry
