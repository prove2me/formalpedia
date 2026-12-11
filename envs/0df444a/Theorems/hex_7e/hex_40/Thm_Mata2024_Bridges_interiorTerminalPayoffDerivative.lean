-- Prove2me | Theorems.hex_7e.hex_40.Thm_Mata2024_Bridges_interiorTerminalPayoffDerivative
-- name    : Mata2024.Bridges.interiorTerminalPayoffDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:46:35.105397+00:00
-- url     : https://prove2.me/theorems/7e408638-1f1b-5808-8a0f-31f4e1889baf
-- title:
--   InteriorTerminalPayoffDerivative
-- statement:
--   Both actual initial-reserve difference quotients converge to the killed right-slope occupation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

theorem Mata2024.Bridges.interiorTerminalPayoffDerivative {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) (hC : 0≤C)
    (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0)) (hc : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    HasDerivAt (fun y => fullOccupation M q y (barrier M b y) w)
      (exitOccupation M q b x (rightSlope w)) x := by sorry
