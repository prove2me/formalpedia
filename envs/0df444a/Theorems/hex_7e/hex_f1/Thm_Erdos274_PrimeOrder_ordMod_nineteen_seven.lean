-- Prove2me | Theorems.hex_7e.hex_f1.Thm_Erdos274_PrimeOrder_ordMod_nineteen_seven
-- name    : Erdos274.PrimeOrder.ordMod_nineteen_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:43.564402+00:00
-- url     : https://prove2.me/theorems/7ef1af29-352d-5a0b-9f3b-9809f8f3f9aa
-- title:
--   Prime Order: ord Mod nineteen seven
-- statement:
--   The Prime Order construction uses the ord Mod nineteen seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L522-L523
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L522-L523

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

theorem Erdos274.PrimeOrder.ordMod_nineteen_seven : ordMod 19 7 = 3 := by sorry
