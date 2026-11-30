-- Prove2me | Theorems.hex_97.hex_87.Thm_Erdos274_PrimeOrder_primesBelow_twentynine
-- name    : Erdos274.PrimeOrder.primesBelow_twentynine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:17.949821+00:00
-- url     : https://prove2.me/theorems/978750db-3da5-528c-896a-50104b3f1c0c
-- title:
--   Prime Order: primes Below twentynine
-- statement:
--   The Prime Order construction uses the primes Below twentynine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L594-L595
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L594-L595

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

theorem Erdos274.PrimeOrder.primesBelow_twentynine :
    Nat.primesBelow 29 = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by sorry
