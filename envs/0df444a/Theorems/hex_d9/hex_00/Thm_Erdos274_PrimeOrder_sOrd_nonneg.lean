-- Prove2me | Theorems.hex_d9.hex_00.Thm_Erdos274_PrimeOrder_sOrd_nonneg
-- name    : Erdos274.PrimeOrder.sOrd_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:24:34.619317+00:00
-- url     : https://prove2.me/theorems/d9000fd0-2459-5932-bda7-cc1976a20efa
-- title:
--   Prime Order: s Ord nonneg
-- statement:
--   The Prime Order construction uses the s Ord nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L81-L82
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L81-L82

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

theorem Erdos274.PrimeOrder.sOrd_nonneg (p : ℕ) : 0 ≤ sOrd p := by sorry
