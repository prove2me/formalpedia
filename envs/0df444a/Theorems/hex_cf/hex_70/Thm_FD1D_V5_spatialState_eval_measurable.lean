-- Prove2me | Theorems.hex_cf.hex_70.Thm_FD1D_V5_spatialState_eval_measurable
-- name    : FD1D.V5.spatialState_eval_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:10.810827+00:00
-- url     : https://prove2.me/theorems/cf701a24-1ced-5358-8b43-1b4437b4d30a
-- title:
--   V5: spatial State eval measurable
-- statement:
--   The V5 construction uses the spatial State eval measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L86-L88
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L86-L88

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialState_eval_measurable (j : Fin m) :
    Measurable (fun s : SpatialState m => s j) := by sorry
