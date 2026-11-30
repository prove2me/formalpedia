-- Prove2me | Theorems.hex_60.hex_ba.Thm_Erdos274_PrimeOrder_ordMod_twentynine_seventeen
-- name    : Erdos274.PrimeOrder.ordMod_twentynine_seventeen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:36.153818+00:00
-- url     : https://prove2.me/theorems/60bae247-274f-430f-8ead-2df5c13d7fdd
-- title:
--   Prime Order: ord Mod twentynine seventeen
-- statement:
--   The Prime Order construction uses the ord Mod twentynine seventeen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L615-L616
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L615-L616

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

theorem Erdos274.PrimeOrder.ordMod_twentynine_seventeen : ordMod 29 17 = 4 := by sorry
