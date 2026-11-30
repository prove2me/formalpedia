-- Prove2me | Theorems.hex_cd.hex_d7.Thm_Erdos274_PrimeOrder_ordMod_twentynine_eleven
-- name    : Erdos274.PrimeOrder.ordMod_twentynine_eleven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:30.017297+00:00
-- url     : https://prove2.me/theorems/cdd79322-d12d-4b20-8d5d-431776877b5c
-- title:
--   Prime Order: ord Mod twentynine eleven
-- statement:
--   The Prime Order construction uses the ord Mod twentynine eleven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L609-L610
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L609-L610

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

theorem Erdos274.PrimeOrder.ordMod_twentynine_eleven : ordMod 29 11 = 28 := by sorry
