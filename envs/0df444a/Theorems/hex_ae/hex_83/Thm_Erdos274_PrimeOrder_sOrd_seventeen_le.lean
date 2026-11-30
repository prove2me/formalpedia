-- Prove2me | Theorems.hex_ae.hex_83.Thm_Erdos274_PrimeOrder_sOrd_seventeen_le
-- name    : Erdos274.PrimeOrder.sOrd_seventeen_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:37.9388+00:00
-- url     : https://prove2.me/theorems/ae837ba9-6843-4bcc-884e-9fd3225ea6d2
-- title:
--   Prime Order: s Ord seventeen le
-- statement:
--   `S₁₇ < 1/250`, the constant of `cePrime_seventeen`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L504-L507
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L504-L507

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

theorem Erdos274.PrimeOrder.sOrd_seventeen_le : sOrd 17 ≤ 1 / 250 := by sorry
