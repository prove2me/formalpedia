-- Prove2me | Theorems.hex_97.hex_9b.Thm_Erdos274_PrimeOrder_primesBelow_mono
-- name    : Erdos274.PrimeOrder.primesBelow_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:12:23.709095+00:00
-- url     : https://prove2.me/theorems/979b3d0e-de55-4f7f-9171-0f4c98c759d1
-- title:
--   Prime Order: primes Below mono
-- statement:
--   The Prime Order construction uses the primes Below mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L245-L246
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L245-L246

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

theorem Erdos274.PrimeOrder.primesBelow_mono {m n : ℕ} (h : m ≤ n) : m.primesBelow ⊆ n.primesBelow := by sorry
