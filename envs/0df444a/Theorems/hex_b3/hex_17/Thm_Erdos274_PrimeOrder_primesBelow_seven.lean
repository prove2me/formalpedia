-- Prove2me | Theorems.hex_b3.hex_17.Thm_Erdos274_PrimeOrder_primesBelow_seven
-- name    : Erdos274.PrimeOrder.primesBelow_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:12:27.358391+00:00
-- url     : https://prove2.me/theorems/b317346d-2a59-4380-beed-eeeb2da600d8
-- title:
--   Prime Order: primes Below seven
-- statement:
--   The Prime Order construction uses the primes Below seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L377-L377
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L377-L377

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

theorem Erdos274.PrimeOrder.primesBelow_seven : Nat.primesBelow 7 = {2, 3, 5} := by sorry
