-- Prove2me | Theorems.hex_c8.hex_b4.Thm_FD1D_V5_spatialStep_measurable
-- name    : FD1D.V5.spatialStep_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:26.621278+00:00
-- url     : https://prove2.me/theorems/c8b4cf55-83a7-5a69-ad38-194c9ba8c9b8
-- title:
--   V5: spatial Step measurable
-- statement:
--   Joint measurability of one step in the state and its two noise inputs.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L289-L327
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L289-L327

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialStep_measurable
    (L : ℕ) (a : ℝ) (fallback : Fin m) :
    Measurable (fun p : SpatialState m × (unitInterval × unitInterval) =>
      spatialStep L a fallback p.1 p.2) := by sorry
