-- Prove2me | Theorems.hex_d9.hex_96.Thm_Erdos274_PrimeOrder_ordMod_nineteen_seventeen
-- name    : Erdos274.PrimeOrder.ordMod_nineteen_seventeen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:49.985485+00:00
-- url     : https://prove2.me/theorems/d9962c5c-fc18-5185-a5d2-92d278952f21
-- title:
--   Prime Order: ord Mod nineteen seventeen
-- statement:
--   The Prime Order construction uses the ord Mod nineteen seventeen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L531-L532
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L531-L532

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

theorem Erdos274.PrimeOrder.ordMod_nineteen_seventeen : ordMod 19 17 = 9 := by sorry
