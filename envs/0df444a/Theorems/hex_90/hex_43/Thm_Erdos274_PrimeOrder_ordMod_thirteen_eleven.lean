-- Prove2me | Theorems.hex_90.hex_43.Thm_Erdos274_PrimeOrder_ordMod_thirteen_eleven
-- name    : Erdos274.PrimeOrder.ordMod_thirteen_eleven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:10.169652+00:00
-- url     : https://prove2.me/theorems/90430cc0-b9cc-412b-8b2c-b8ee0ff96a8a
-- title:
--   Prime Order: ord Mod thirteen eleven
-- statement:
--   The Prime Order construction uses the ord Mod thirteen eleven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L457-L458
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L457-L458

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

theorem Erdos274.PrimeOrder.ordMod_thirteen_eleven : ordMod 13 11 = 12 := by sorry
