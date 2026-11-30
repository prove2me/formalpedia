-- Prove2me | Theorems.hex_bf.hex_9d.Thm_Erdos274_PrimeOrder_piBelow_nineteen
-- name    : Erdos274.PrimeOrder.piBelow_nineteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:50.504435+00:00
-- url     : https://prove2.me/theorems/bf9d7335-699a-474c-8b65-7f924d9e348e
-- title:
--   Prime Order: pi Below nineteen
-- statement:
--   The Prime Order construction uses the pi Below nineteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L534-L536
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L534-L536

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

theorem Erdos274.PrimeOrder.piBelow_nineteen : piBelow 19 = 17017 / 3072 := by sorry
