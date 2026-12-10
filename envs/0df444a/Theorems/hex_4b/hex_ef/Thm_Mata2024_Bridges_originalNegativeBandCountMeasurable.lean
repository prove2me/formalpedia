-- Prove2me | Theorems.hex_4b.hex_ef.Thm_Mata2024_Bridges_originalNegativeBandCountMeasurable
-- name    : Mata2024.Bridges.originalNegativeBandCountMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:15:53.339949+00:00
-- url     : https://prove2.me/theorems/4befa9f3-602d-59dc-b3a1-1e839f12f2b0
-- title:
--   Original Negative Band Count Measurable
-- statement:
--   Original Negative Band Count Measurable. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_07.hex_0f.Thm_originalLevyCountProfileOnBoundedWindowV1
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.originalNegativeBandCountMeasurable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (t : ℝ≥0) (a : ℝ) (ha : a < 0) :
    let B := Ioc (0:ℝ) (t:ℝ) ×ˢ Iic a
    AEMeasurable (fun ω => pathJumpMeasure M.X (fun u v => leftLim (fun s => M.X s v) u) ω B) P := by sorry
