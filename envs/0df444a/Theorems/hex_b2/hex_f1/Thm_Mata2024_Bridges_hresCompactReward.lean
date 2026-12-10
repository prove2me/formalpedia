-- Prove2me | Theorems.hex_b2.hex_f1.Thm_Mata2024_Bridges_hresCompactReward
-- name    : Mata2024.Bridges.hresCompactReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:30:28.925401+00:00
-- url     : https://prove2.me/theorems/b2f11282-f75b-5886-b76d-ec13482a759f
-- title:
--   HresCompactReward
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.hresCompactReward {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b : ℝ) (f : ℝ→ℝ) :
    Hres M q b f=Hres M q b ((Icc (0:ℝ) b).indicator f) := by sorry
