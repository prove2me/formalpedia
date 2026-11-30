-- Prove2me | Theorems.hex_7e.hex_0d.Thm_FD1D_V5_spatialStep_noise_measurable
-- name    : FD1D.V5.spatialStep_noise_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:41.10505+00:00
-- url     : https://prove2.me/theorems/7e0d02a8-40e7-5898-b83e-44c5105520db
-- title:
--   V5: spatial Step noise measurable
-- statement:
--   The V5 construction uses the spatial Step noise measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L329-L333
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L329-L333

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialStep_noise_measurable
    (L : ℕ) (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    Measurable (spatialStep L a fallback s) := by sorry
