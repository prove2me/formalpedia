-- Prove2me | Theorems.hex_93.hex_3c.Thm_FD1D_V5_toConfiguration_leaf
-- name    : FD1D.V5.toConfiguration_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:11.128882+00:00
-- url     : https://prove2.me/theorems/933c28c0-5ae8-5d70-a977-381d22a4aa8e
-- title:
--   V5: to Configuration leaf
-- statement:
--   The V5 construction uses the to Configuration leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L42-L44
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L42-L44

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.toConfiguration_leaf (L : ℕ) (s : SpatialState m) (j : Fin m) :
    (toConfiguration L s).leaf j = spatialLeaves L s j := by sorry

attribute [defeq] FD1D.V5.toConfiguration_leaf
