-- Prove2me | Theorems.hex_4d.hex_f4.Thm_Erdos274_PrimeOrder_ordMod_eleven_three
-- name    : Erdos274.PrimeOrder.ordMod_eleven_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:41.579085+00:00
-- url     : https://prove2.me/theorems/4df40a5a-5c9f-4a9a-abf5-36deaa73e18f
-- title:
--   Prime Order: ord Mod eleven three
-- statement:
--   The Prime Order construction uses the ord Mod eleven three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L422-L423
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L422-L423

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

theorem Erdos274.PrimeOrder.ordMod_eleven_three : ordMod 11 3 = 5 := by sorry
