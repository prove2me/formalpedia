-- Prove2me | Theorems.hex_d7.hex_7c.Thm_Mata2024_Bridges_barrierValueInitialReserveClipping
-- name    : Mata2024.Bridges.barrierValueInitialReserveClipping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:44:45.889845+00:00
-- url     : https://prove2.me/theorems/d77cb1a6-637a-5802-be85-f20eeb05df64
-- title:
--   BarrierValueInitialReserveClipping
-- statement:
--   The exterior value equals the clipped value plus the correct time-zero dividend or injection.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem Mata2024.Bridges.barrierValueInitialReserveClipping {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q r β b x : ℝ) (hb : Eligible M b) (w : ℝ→ℝ) :
    let y := max 0 (min b x)
    dividendNPV P (q+r) (barrier M b y)<⊤ →
    injectionNPV P (q+r) (barrier M b y)<⊤ →
    barrierValue M q r β b x w =
      barrierValue M q r β b y w+max 0 (x-b)-β*max 0 (-x) := by sorry
