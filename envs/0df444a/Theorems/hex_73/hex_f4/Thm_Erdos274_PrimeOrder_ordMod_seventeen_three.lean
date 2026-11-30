-- Prove2me | Theorems.hex_73.hex_f4.Thm_Erdos274_PrimeOrder_ordMod_seventeen_three
-- name    : Erdos274.PrimeOrder.ordMod_seventeen_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:19.98277+00:00
-- url     : https://prove2.me/theorems/73f4faaf-a766-4036-b32f-5a27894ed09a
-- title:
--   Prime Order: ord Mod seventeen three
-- statement:
--   The Prime Order construction uses the ord Mod seventeen three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L481-L482
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L481-L482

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

theorem Erdos274.PrimeOrder.ordMod_seventeen_three : ordMod 17 3 = 16 := by sorry
