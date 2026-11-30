-- Prove2me | Theorems.hex_49.hex_c1.Thm_Erdos274_PrimeOrder_ordMod_twentynine_two
-- name    : Erdos274.PrimeOrder.ordMod_twentynine_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:23.106734+00:00
-- url     : https://prove2.me/theorems/49c1d1cb-2937-5b53-ac67-0ec1e97d97e0
-- title:
--   Prime Order: ord Mod twentynine two
-- statement:
--   The Prime Order construction uses the ord Mod twentynine two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L597-L598
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L597-L598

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

theorem Erdos274.PrimeOrder.ordMod_twentynine_two : ordMod 29 2 = 28 := by sorry
