-- Prove2me | Theorems.hex_66.hex_b4.Thm_Erdos274_PrimeOrder_ordMod_twentynine_thirteen
-- name    : Erdos274.PrimeOrder.ordMod_twentynine_thirteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:38.385022+00:00
-- url     : https://prove2.me/theorems/66b4f19a-3be9-4f77-bcb7-565c8b7f4106
-- title:
--   Prime Order: ord Mod twentynine thirteen
-- statement:
--   The Prime Order construction uses the ord Mod twentynine thirteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L612-L613
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L612-L613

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

theorem Erdos274.PrimeOrder.ordMod_twentynine_thirteen : ordMod 29 13 = 14 := by sorry
