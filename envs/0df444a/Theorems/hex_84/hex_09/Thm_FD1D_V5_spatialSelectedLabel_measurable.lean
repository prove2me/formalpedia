-- Prove2me | Theorems.hex_84.hex_09.Thm_FD1D_V5_spatialSelectedLabel_measurable
-- name    : FD1D.V5.spatialSelectedLabel_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:25.163054+00:00
-- url     : https://prove2.me/theorems/8409881b-e3af-5ba6-b4ce-4e71beb746dd
-- title:
--   V5: spatial Selected Label measurable
-- statement:
--   Joint measurability of the selected label in state and demand.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L181-L204
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L181-L204

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialSelectedLabel_measurable
    (L : ℕ) (a : ℝ) (fallback : Fin m) :
    Measurable (fun p : SpatialState m × unitInterval =>
      spatialSelectedLabel L a fallback p.1 p.2) := by sorry
