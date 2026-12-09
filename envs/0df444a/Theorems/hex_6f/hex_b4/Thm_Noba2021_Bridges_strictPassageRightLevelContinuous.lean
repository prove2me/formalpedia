-- Prove2me | Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
-- name    : Noba2021.Bridges.strictPassageRightLevelContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:52:36.135596+00:00
-- url     : https://prove2.me/theorems/6fb48f75-73df-55e6-946c-e066d59d13d1
-- title:
--   Strict passage time is right-continuous in its crossing level
-- statement:
--   A strict crossing below any proposed upper time remains a crossing for a slightly higher level.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.strictPassageRightLevelContinuous (Y : ℝ≥0 → ℝ) (a : ℝ) :
    Tendsto (fun b => (firstAbove (fun t (_ : Unit) => Y t) b () : WithTop ℝ≥0))
      (𝓝[>] a) (𝓝 (firstAbove (fun t (_ : Unit) => Y t) a () : WithTop ℝ≥0)) := by sorry
