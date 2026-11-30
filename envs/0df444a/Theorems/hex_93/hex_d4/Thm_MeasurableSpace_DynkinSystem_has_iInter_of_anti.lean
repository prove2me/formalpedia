-- Prove2me | Theorems.hex_93.hex_d4.Thm_MeasurableSpace_DynkinSystem_has_iInter_of_anti
-- name    : MeasurableSpace.DynkinSystem.has_iInter_of_anti
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:32:17.850715+00:00
-- url     : https://prove2.me/theorems/93d4cb18-1522-5d16-88d9-6af7e941d2cb
-- title:
--   Measurable Space Dynkin System: has i Inter of anti
-- statement:
--   The source theorem `MeasurableSpace.DynkinSystem.has_iInter_of_anti` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/SetAlgebra.lean#L115-L130

import Definitions.hex_ff.hex_f8.Def_BrownianMotion_Auxiliary_SetAlgebra_F000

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

theorem MeasurableSpace.DynkinSystem.has_iInter_of_anti {α : Type*} (d : DynkinSystem α)
    {B : ℕ → Set α} (h_anti : Antitone B) (hB : ∀ (i : ℕ), d.Has (B i)) : d.Has (⋂ i, B i) := by sorry
