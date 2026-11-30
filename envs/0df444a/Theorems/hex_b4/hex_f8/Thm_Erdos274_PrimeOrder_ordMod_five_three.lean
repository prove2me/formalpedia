-- Prove2me | Theorems.hex_b4.hex_f8.Thm_Erdos274_PrimeOrder_ordMod_five_three
-- name    : Erdos274.PrimeOrder.ordMod_five_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:21.810811+00:00
-- url     : https://prove2.me/theorems/b4f8759f-a162-40c7-b1d6-3ae44a58b8aa
-- title:
--   Prime Order: ord Mod five three
-- statement:
--   The Prime Order construction uses the ord Mod five three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L363-L364
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L363-L364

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

theorem Erdos274.PrimeOrder.ordMod_five_three : ordMod 5 3 = 4 := by sorry
