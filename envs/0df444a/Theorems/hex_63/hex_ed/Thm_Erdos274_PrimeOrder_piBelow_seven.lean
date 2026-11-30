-- Prove2me | Theorems.hex_63.hex_ed.Thm_Erdos274_PrimeOrder_piBelow_seven
-- name    : Erdos274.PrimeOrder.piBelow_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:27.981192+00:00
-- url     : https://prove2.me/theorems/63ed597c-6b01-495d-ac00-5074e5e87dbe
-- title:
--   Prime Order: pi Below seven
-- statement:
--   The Prime Order construction uses the pi Below seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L388-L390
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L388-L390

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset

theorem Erdos274.PrimeOrder.piBelow_seven : piBelow 7 = 15 / 4 := by sorry
