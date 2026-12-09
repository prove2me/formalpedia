-- Prove2me | Theorems.hex_8d.hex_8b.Thm_Noba2021_Bridges_runningSupUnchangedAtDrawdown
-- name    : Noba2021.Bridges.runningSupUnchangedAtDrawdown
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:44:59.24807+00:00
-- url     : https://prove2.me/theorems/8d8b6838-b6ac-59c0-ba1b-b3bbf466950a
-- title:
--   No atom of the running supremum at a genuine drawdown
-- statement:
--   If the driving path is strictly below its running maximum at a positive time, all approximating records for that maximum can be chosen strictly earlier. Thus the active cumulative regulator has no atom at the opposite boundary switch.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.runningSupUnchangedAtDrawdown (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (t : ℝ≥0) (ht : 0 < t)
    (hr : p t < LevyExtrema.SBA.runSup p t) :
    leftLim (LevyExtrema.SBA.runSup p) t = LevyExtrema.SBA.runSup p t := by sorry
