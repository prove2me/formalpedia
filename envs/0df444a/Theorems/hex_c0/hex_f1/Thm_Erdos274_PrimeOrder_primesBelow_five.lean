-- Prove2me | Theorems.hex_c0.hex_f1.Thm_Erdos274_PrimeOrder_primesBelow_five
-- name    : Erdos274.PrimeOrder.primesBelow_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:55.360298+00:00
-- url     : https://prove2.me/theorems/c0f1bb5d-7827-4cbf-bc6a-98a8bbd722fe
-- title:
--   Prime Order: primes Below five
-- statement:
--   The Prime Order construction uses the primes Below five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L358-L358
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L358-L358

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

theorem Erdos274.PrimeOrder.primesBelow_five : Nat.primesBelow 5 = {2, 3} := by sorry
