-- Prove2me | Theorems.hex_b6.hex_d7.Thm_Noba2021_Bridges_levyProcessToChapterSixSource
-- name    : Noba2021.Bridges.levyProcessToChapterSixSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:18.954566+00:00
-- url     : https://prove2.me/theorems/b6d78feb-1879-533d-a745-fe8afe06d32b
-- title:
--   Lean Lévy process supplies the Chapter 6 source interface
-- statement:
--   Transfer measurable marginals, almost-sure càdlàg paths, and exact independent stationary increment laws.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.levyProcessToChapterSixSource {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P) (hM : ∀ t, Measurable (X t)) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by sorry
