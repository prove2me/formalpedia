-- Prove2me | Theorems.hex_56.hex_c5.Thm_FD1D_V5_spatialLeaf_measurable
-- name    : FD1D.V5.spatialLeaf_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:37:18.243759+00:00
-- url     : https://prove2.me/theorems/56c5f2d2-c922-448d-b350-33844457c8ec
-- title:
--   V5: spatial Leaf measurable
-- statement:
--   The V5 construction uses the spatial Leaf measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L94-L97
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L94-L97

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialLeaf_measurable (L : ℕ) (j : Fin m) :
    Measurable (fun s : SpatialState m => spatialLeaves L s j) := by sorry
