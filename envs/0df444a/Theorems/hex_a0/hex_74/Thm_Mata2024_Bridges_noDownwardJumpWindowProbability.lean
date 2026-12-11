-- Prove2me | Theorems.hex_a0.hex_74.Thm_Mata2024_Bridges_noDownwardJumpWindowProbability
-- name    : Mata2024.Bridges.noDownwardJumpWindowProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:44:39.610116+00:00
-- url     : https://prove2.me/theorems/a074c636-076d-5a37-bc15-4938a7fb6d8e
-- title:
--   No Downward Jump Window Probability
-- statement:
--   No Downward Jump Window Probability. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.noDownwardJumpWindowProbability {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hFin : M.ν (Iio (0:ℝ)) < ⊤) (T : ℝ≥0) :
    P {ω | ∀ t ∈ Ioc (0:ℝ≥0) T, leftLim (fun s => M.X s ω) t ≤ M.X t ω} =
      ENNReal.ofReal (Real.exp (-((T:ℝ)*(M.ν (Iio (0:ℝ))).toReal))) := by sorry
