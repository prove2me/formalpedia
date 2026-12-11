-- Prove2me | Theorems.hex_8c.hex_81.Thm_Mata2024_Bridges_originalNegativeBandZeroCount
-- name    : Mata2024.Bridges.originalNegativeBandZeroCount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:49:00.935306+00:00
-- url     : https://prove2.me/theorems/8c8151e6-7cbe-56a1-b949-1b9349bbdb1b
-- title:
--   Original Negative Band Zero Count
-- statement:
--   Original Negative Band Zero Count. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.originalNegativeBandZeroCount {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (t : ℝ≥0) (a : ℝ) (ha : a < 0) :
    let B := Ioc (0:ℝ) (t:ℝ) ×ˢ Iic a
    P {ω | pathJumpMeasure M.X (fun u v => leftLim (fun s => M.X s v) u) ω B = 0} =
      ENNReal.ofReal (Real.exp (-((t:ℝ)*(M.ν (Iic a)).toReal))) := by sorry
