-- Prove2me | Theorems.hex_65.hex_5f.Thm_Erdos274_PrimeOrder_ordMod_twentynine_three
-- name    : Erdos274.PrimeOrder.ordMod_twentynine_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:22.943467+00:00
-- url     : https://prove2.me/theorems/655f0353-5a20-472f-b0ae-dd53f5c05720
-- title:
--   Prime Order: ord Mod twentynine three
-- statement:
--   The Prime Order construction uses the ord Mod twentynine three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L600-L601
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L600-L601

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

theorem Erdos274.PrimeOrder.ordMod_twentynine_three : ordMod 29 3 = 28 := by sorry
