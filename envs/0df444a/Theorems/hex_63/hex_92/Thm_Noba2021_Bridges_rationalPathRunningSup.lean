-- Prove2me | Theorems.hex_63.hex_92.Thm_Noba2021_Bridges_rationalPathRunningSup
-- name    : Noba2021.Bridges.rationalPathRunningSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:24:56.962236+00:00
-- url     : https://prove2.me/theorems/6392958f-4898-581a-a6f3-c55291c77ff3
-- title:
--   Running supremum from clamped rational coordinates
-- statement:
--   Use right continuity to recover the compact running supremum from countably many coordinates.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.rationalPathRunningSup (Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hrω : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hbω : BddAbove ((fun s => |Y s|) '' Icc 0 T)) :
    ((⨆ q : ℚ, ENNReal.ofReal (|Y (min T (Real.toNNReal (q : ℝ)))|))).toReal =
      LevyExtrema.SBA.runSup (fun s => |Y s|) T := by sorry
