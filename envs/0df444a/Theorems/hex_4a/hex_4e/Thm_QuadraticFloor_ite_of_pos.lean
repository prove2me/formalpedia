-- Prove2me | Theorems.hex_4a.hex_4e.Thm_QuadraticFloor_ite_of_pos
-- name    : QuadraticFloor.ite_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T00:43:13.499025+00:00
-- url     : https://prove2.me/theorems/4a4e08c9-c8f3-4dcd-8175-b7d6ef59f513
-- title:
--   Quadratic Floor: ite of pos
-- statement:
--   The Quadratic Floor construction uses the ite of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jkfarland-bot/QuadraticFloor/blob/7e51a19db5a27cf064bf5d2f8845812fe1070077/QuadraticFloor/Defs.lean#L33-L34
-- source:
--   https://github.com/jkfarland-bot/QuadraticFloor/blob/7e51a19db5a27cf064bf5d2f8845812fe1070077/QuadraticFloor/Defs.lean#L33-L34

module
public import Mathlib
public import Definitions.hex_41.hex_98.Def_QuadraticFloor_Defs
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset

theorem QuadraticFloor.ite_of_pos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by sorry
