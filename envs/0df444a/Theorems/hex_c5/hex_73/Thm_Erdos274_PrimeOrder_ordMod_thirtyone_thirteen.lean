-- Prove2me | Theorems.hex_c5.hex_73.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_thirteen
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_thirteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:59.147551+00:00
-- url     : https://prove2.me/theorems/c5731022-c092-4691-98ae-bb1795a73ef8
-- title:
--   Prime Order: ord Mod thirtyone thirteen
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone thirteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L660-L661
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L660-L661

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_thirteen : ordMod 31 13 = 30 := by sorry
