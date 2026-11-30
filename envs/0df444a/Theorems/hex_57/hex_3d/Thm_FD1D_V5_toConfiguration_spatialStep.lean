-- Prove2me | Theorems.hex_57.hex_3d.Thm_FD1D_V5_toConfiguration_spatialStep
-- name    : FD1D.V5.toConfiguration_spatialStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:26.111717+00:00
-- url     : https://prove2.me/theorems/573d6635-fb43-557c-9a2e-384af0458c8f
-- title:
--   V5: to Configuration spatial Step
-- statement:
--   Coordinate update and `actualStep` are the same certified configuration.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L224-L256
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L224-L256

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.toConfiguration_spatialStep
    (L : ℕ) (a : ℝ) (fallback : Fin m)
    (s : SpatialState m) (z : unitInterval × unitInterval) :
    toConfiguration L (spatialStep L a fallback s z) =
      Dynamics.actualStep a (toConfiguration L s) fallback
        (z.1 : ℝ) (z.2 : ℝ) z.2.property := by sorry
