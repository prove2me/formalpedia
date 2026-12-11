-- Prove2me | Theorems.hex_4e.hex_9e.Thm_Mata2024_Bridges_zeroBarrierSurvival
-- name    : Mata2024.Bridges.zeroBarrierSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:44:58.878434+00:00
-- url     : https://prove2.me/theorems/4e9eb979-4152-5c89-a1d4-570f9cdaa1d5
-- title:
--   Zero Barrier Survival
-- statement:
--   Zero Barrier Survival. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.zeroBarrierSurvival {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (hBV : BV M) (hd : 0 ≤ adjustedDrift M) (hFin : M.ν (Iio (0:ℝ)) < ⊤)
    (t : ℝ≥0) :
    P {ω | (t:WithTop ℝ≥0) < strictBelow (upper M 0 0) 0 ω} =
      ENNReal.ofReal (Real.exp (-((t:ℝ)*(M.ν (Iio (0:ℝ))).toReal))) := by sorry
