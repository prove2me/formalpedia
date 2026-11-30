-- Prove2me | Theorems.hex_66.hex_04.Thm_Erdos274_PrimeOrder_ordMod_seventeen_two
-- name    : Erdos274.PrimeOrder.ordMod_seventeen_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:14.1648+00:00
-- url     : https://prove2.me/theorems/6604b24c-5976-437b-be53-11fd62563e26
-- title:
--   Prime Order: ord Mod seventeen two
-- statement:
--   The Prime Order construction uses the ord Mod seventeen two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L478-L479
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L478-L479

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

theorem Erdos274.PrimeOrder.ordMod_seventeen_two : ordMod 17 2 = 8 := by sorry
