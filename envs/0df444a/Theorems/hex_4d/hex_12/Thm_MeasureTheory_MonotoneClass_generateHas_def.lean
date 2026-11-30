-- Prove2me | Theorems.hex_4d.hex_12.Thm_MeasureTheory_MonotoneClass_generateHas_def
-- name    : MeasureTheory.MonotoneClass.generateHas_def
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:45:10.896699+00:00
-- url     : https://prove2.me/theorems/4d12302b-c84b-4fb3-93f2-749c2c3f2ca6
-- title:
--   Measure Theory Monotone Class: generate Has def
-- statement:
--   The source theorem `MeasureTheory.MonotoneClass.generateHas_def` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/SetAlgebra.lean#L167-L167

import Definitions.hex_ba.hex_89.Def_BrownianMotion_Auxiliary_SetAlgebra_F005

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

section PiSystem

-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

end PiSystem



variable {s : Set (Set α)}

theorem MeasureTheory.MonotoneClass.generateHas_def : (generate s).Has = GenerateHas s := by sorry
