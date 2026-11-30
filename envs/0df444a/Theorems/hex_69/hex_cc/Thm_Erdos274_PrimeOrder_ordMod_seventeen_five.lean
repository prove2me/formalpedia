-- Prove2me | Theorems.hex_69.hex_cc.Thm_Erdos274_PrimeOrder_ordMod_seventeen_five
-- name    : Erdos274.PrimeOrder.ordMod_seventeen_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:18.1707+00:00
-- url     : https://prove2.me/theorems/69cc951b-20ae-423c-aba0-07506805acfe
-- title:
--   Prime Order: ord Mod seventeen five
-- statement:
--   The Prime Order construction uses the ord Mod seventeen five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L484-L485
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L484-L485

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

theorem Erdos274.PrimeOrder.ordMod_seventeen_five : ordMod 17 5 = 16 := by sorry
