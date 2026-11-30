-- Prove2me | Theorems.hex_a6.hex_84.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_five
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:53.310727+00:00
-- url     : https://prove2.me/theorems/a68440c1-7f7c-4fe8-a179-8515abf8e1d1
-- title:
--   Prime Order: ord Mod thirtyone five
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L651-L652
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L651-L652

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_five : ordMod 31 5 = 3 := by sorry
