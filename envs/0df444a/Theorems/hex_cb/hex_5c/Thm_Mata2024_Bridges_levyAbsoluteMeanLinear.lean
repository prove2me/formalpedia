-- Prove2me | Theorems.hex_cb.hex_5c.Thm_Mata2024_Bridges_levyAbsoluteMeanLinear
-- name    : Mata2024.Bridges.levyAbsoluteMeanLinear
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:59.24587+00:00
-- url     : https://prove2.me/theorems/cb5c97cf-6bf5-55b5-8ba2-72e23892a8c3
-- title:
--   Levy Absolute Mean Linear
-- statement:
--   Levy Absolute Mean Linear. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.levyAbsoluteMeanLinear {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0,
      (∫ ω,|M.X t ω| ∂P) ≤ C*(1+(t:ℝ)) := by sorry
