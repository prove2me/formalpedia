-- Prove2me | Theorems.hex_c1.hex_00.Thm_MeasurableSpace_DynkinSystem_has_iUnion_of_mono
-- name    : MeasurableSpace.DynkinSystem.has_iUnion_of_mono
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:32:25.2375+00:00
-- url     : https://prove2.me/theorems/c10096ff-9dc3-40e2-b424-25d2d0ddf4b0
-- title:
--   Measurable Space Dynkin System: has i Union of mono
-- statement:
--   The source theorem `MeasurableSpace.DynkinSystem.has_iUnion_of_mono` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/SetAlgebra.lean#L98-L113

import Definitions.hex_57.hex_cd.Def_BrownianMotion_Auxiliary_SetAlgebra_F002

/-
Copyright (c) 2024 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open MeasurableSpace Set

open MeasureTheory

variable {α : Type*}

/-
This file is ready to be upstreamed to Mathlilb almost as it is, just move the PiSystem section to
the Mathlib.MeasureTheory.PiSystem file, the rest can be put at the end of
Mathlib.MeasureTheory.SetAlgebra as it is.
Remember to update the docstrings of the Mathlib files accordingly.
-/

open MeasureTheory.MonotoneClass

variable (C : MonotoneClass α)



-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

theorem MeasurableSpace.DynkinSystem.has_iUnion_of_mono {α : Type*} (d : DynkinSystem α)
    {A : ℕ → Set α} (h_mono : Monotone A) (hA : ∀ (i : ℕ), d.Has (A i)) : d.Has (⋃ i, A i) := by sorry
