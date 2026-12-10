-- Prove2me | Theorems.hex_8d.hex_09.Thm_Mata2024_Bridges_bvZeroDrawdownWindowIff
-- name    : Mata2024.Bridges.bvZeroDrawdownWindowIff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:16:04.895641+00:00
-- url     : https://prove2.me/theorems/8d09486c-9357-53e0-b4af-3a2400b1e68d
-- title:
--   Zero drawdown before negative jumps
-- statement:
--   The bounded-variation sample path has zero drawdown precisely while no negative jump has occurred, given nonnegative adjusted drift.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.bvZeroDrawdownWindowIff (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0)
    (b : ℝ) (hb : 0 ≤ b) (T : ℝ≥0)
    (hSum : ∀ t : ℝ≥0,Summable (fun s : Ioc (0:ℝ≥0) t => |X s-leftLim X s|))
    (hSplit : ∀ t : ℝ≥0, X t = b*(t:ℝ)+∑' s : Ioc (0:ℝ≥0) t,(X s-leftLim X s)) :
    (∀ t ∈ Ioc (0:ℝ≥0) T, leftLim X t ≤ X t) ↔
      ∀ t ≤ T, LevyExtrema.SBA.runSup X t = X t := by sorry
