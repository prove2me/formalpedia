-- Prove2me | Theorems.hex_57.hex_d5.Thm_Mata2024_Bridges_levyNegativeFiniteBand
-- name    : Mata2024.Bridges.levyNegativeFiniteBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:15:22.956352+00:00
-- url     : https://prove2.me/theorems/57d58910-7951-5916-ad6d-991201460b00
-- title:
--   Levy Negative Finite Band
-- statement:
--   Levy Negative Finite Band. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.levyNegativeFiniteBand {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a : ℝ) (ha : a<0) :
    M.ν (Iic a) < ⊤ := by sorry
