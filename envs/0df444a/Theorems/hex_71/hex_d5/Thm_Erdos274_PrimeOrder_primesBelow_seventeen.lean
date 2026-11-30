-- Prove2me | Theorems.hex_71.hex_d5.Thm_Erdos274_PrimeOrder_primesBelow_seventeen
-- name    : Erdos274.PrimeOrder.primesBelow_seventeen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:11.884557+00:00
-- url     : https://prove2.me/theorems/71d5ea46-34fb-4116-bbe8-f1e5dced5a8b
-- title:
--   Prime Order: primes Below seventeen
-- statement:
--   The Prime Order construction uses the primes Below seventeen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L476-L476
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L476-L476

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

theorem Erdos274.PrimeOrder.primesBelow_seventeen : Nat.primesBelow 17 = {2, 3, 5, 7, 11, 13} := by sorry
