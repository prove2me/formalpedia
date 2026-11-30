-- Prove2me | Theorems.hex_d1.hex_a8.Thm_Erdos274_PrimeOrder_ordMod_twentythree_three
-- name    : Erdos274.PrimeOrder.ordMod_twentythree_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:00.053921+00:00
-- url     : https://prove2.me/theorems/d1a831c4-ad7f-4ee0-8f9d-ee763760e784
-- title:
--   Prime Order: ord Mod twentythree three
-- statement:
--   The Prime Order construction uses the ord Mod twentythree three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L557-L558
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L557-L558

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

theorem Erdos274.PrimeOrder.ordMod_twentythree_three : ordMod 23 3 = 11 := by sorry
