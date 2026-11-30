-- Prove2me | Theorems.hex_85.hex_93.Thm_FD1D_V5_spatialSelectedLabel_demand_measurable
-- name    : FD1D.V5.spatialSelectedLabel_demand_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:49.215275+00:00
-- url     : https://prove2.me/theorems/85930755-3924-53dd-a449-4d90844d981b
-- title:
--   V5: spatial Selected Label demand measurable
-- statement:
--   The V5 construction uses the spatial Selected Label demand measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L206-L211
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L206-L211

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialSelectedLabel_demand_measurable
    (L : ℕ) (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    Measurable (fun u : unitInterval =>
      spatialSelectedLabel L a fallback s u) := by sorry
