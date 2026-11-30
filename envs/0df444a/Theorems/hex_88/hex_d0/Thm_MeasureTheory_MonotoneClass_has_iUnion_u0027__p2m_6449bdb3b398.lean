-- Prove2me | Theorems.hex_88.hex_d0.Thm_MeasureTheory_MonotoneClass_has_iUnion_u0027__p2m_6449bdb3b398
-- name    : MeasureTheory.MonotoneClass.has_iUnion_u0027__p2m_6449bdb3b398
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:47:04.763187+00:00
-- url     : https://prove2.me/theorems/88d064cf-7aaa-449e-bc44-7a37ca9363a7
-- title:
--   Measure Theory Monotone Class: has i Union
-- statement:
--   The source theorem `MeasureTheory.MonotoneClass.has_iUnion'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/SetAlgebra.lean#L47-L62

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

theorem MeasureTheory.MonotoneClass.has_iUnion_u0027__p2m_6449bdb3b398 {β} [Nonempty β] [Countable β] [LinearOrder β]
    {A : β → Set α} (hC : ∀ i, C.Has (A i)) (h_mono : Monotone A) :
    C.Has (⋃ i, A i) := by sorry
