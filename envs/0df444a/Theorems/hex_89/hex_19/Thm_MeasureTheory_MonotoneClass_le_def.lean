-- Prove2me | Theorems.hex_89.hex_19.Thm_MeasureTheory_MonotoneClass_le_def
-- name    : MeasureTheory.MonotoneClass.le_def
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:47:08.124744+00:00
-- url     : https://prove2.me/theorems/89191d61-289f-4cf9-979b-fd78e00c5878
-- title:
--   Measure Theory Monotone Class: le def
-- statement:
--   The source theorem `MeasureTheory.MonotoneClass.le_def` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/SetAlgebra.lean#L83-L83

import Definitions.hex_4f.hex_88.Def_BrownianMotion_Auxiliary_SetAlgebra_F001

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

theorem MeasureTheory.MonotoneClass.le_def {C₁ C₂ : MonotoneClass α} : C₁ ≤ C₂ ↔ C₁.Has ≤ C₂.Has := by sorry
