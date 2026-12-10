-- Prove2me | Theorems.hex_72.hex_02.Thm_Mata2024_Bridges_runningSupRightFlatAtPositiveDrawdown
-- name    : Mata2024.Bridges.runningSupRightFlatAtPositiveDrawdown
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:14:09.067529+00:00
-- url     : https://prove2.me/theorems/7202f5de-cfbd-5994-829e-95c6415c0c70
-- title:
--   Running Sup Right Flat At Positive Drawdown
-- statement:
--   Running Sup Right Flat At Positive Drawdown. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.runningSupRightFlatAtPositiveDrawdown (X : ℝ≥0→ℝ) (hX : IsCadlag X) (hZero : X 0 = 0) (t : ℝ≥0)
    (ht : X t < LevyExtrema.SBA.runSup X t) :
    ∃ u>t, LevyExtrema.SBA.runSup X u = LevyExtrema.SBA.runSup X t := by sorry
