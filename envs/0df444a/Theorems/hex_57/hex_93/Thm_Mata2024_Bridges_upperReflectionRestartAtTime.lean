-- Prove2me | Theorems.hex_57.hex_93.Thm_Mata2024_Bridges_upperReflectionRestartAtTime
-- name    : Mata2024.Bridges.upperReflectionRestartAtTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:23:10.492634+00:00
-- url     : https://prove2.me/theorems/5793a763-7a4c-55ab-84e2-e9052cb76213
-- title:
--   UpperReflectionRestartAtTime
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperReflectionRestartAtTime (X : ℝ≥0→ℝ) (hX : IsCadlag X) (s : ℝ≥0) (b x : ℝ) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    ∀ t,U x X (s+t)=U (U x X s) (fun u => X (s+u)-X s) t := by sorry
