-- Prove2me | Theorems.hex_69.hex_d7.Thm_FD1D_V5_spatialCount_spatialStep
-- name    : FD1D.V5.spatialCount_spatialStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:25.539257+00:00
-- url     : https://prove2.me/theorems/69d7859f-9ada-56bf-b2f1-eef63e94593f
-- title:
--   V5: spatial Count spatial Step
-- statement:
--   The coordinate update projects to the corresponding finite leaf move.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L260-L271
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L260-L271

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialCount_spatialStep
    (L : ℕ) (a : ℝ) (fallback : Fin m)
    (s : SpatialState m) (z : unitInterval × unitInterval) :
    spatialCount L (spatialStep L a fallback s z) =
      InventoryState.move (spatialCount L s)
        (Dynamics.selectedDeletedLeaf
          a (toConfiguration L s) fallback (z.1 : ℝ))
        (DyadicMass.uniformArrivalLeaf L (z.2 : ℝ)) := by sorry
