-- Prove2me | Theorems.hex_50.hex_7c.Thm_FD1D_V5_spatialLeaves_measurable
-- name    : FD1D.V5.spatialLeaves_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:25.736968+00:00
-- url     : https://prove2.me/theorems/507c2774-e1f1-5038-9ce9-c37067f7ab1f
-- title:
--   V5: spatial Leaves measurable
-- statement:
--   The V5 construction uses the spatial Leaves measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L99-L102
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L99-L102

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialLeaves_measurable (L : ℕ) :
    Measurable (spatialLeaves L : SpatialState m → Fin m → DyadicNode L) := by sorry
