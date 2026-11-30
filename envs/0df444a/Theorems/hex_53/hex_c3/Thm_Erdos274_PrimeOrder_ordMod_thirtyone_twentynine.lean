-- Prove2me | Theorems.hex_53.hex_c3.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_twentynine
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_twentynine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:02.936636+00:00
-- url     : https://prove2.me/theorems/53c322a6-6ae1-557b-a381-dadb3ae7668c
-- title:
--   Prime Order: ord Mod thirtyone twentynine
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone twentynine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L672-L673
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L672-L673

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_twentynine : ordMod 31 29 = 10 := by sorry
