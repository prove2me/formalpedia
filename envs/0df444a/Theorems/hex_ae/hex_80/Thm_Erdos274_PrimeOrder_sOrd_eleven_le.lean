-- Prove2me | Theorems.hex_ae.hex_80.Thm_Erdos274_PrimeOrder_sOrd_eleven_le
-- name    : Erdos274.PrimeOrder.sOrd_eleven_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:53.491835+00:00
-- url     : https://prove2.me/theorems/ae80afe0-b717-4ba3-acee-41a05536845d
-- title:
--   Prime Order: s Ord eleven le
-- statement:
--   `S₁₁ < 1/180`, the constant of `cePrime_eleven`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L436-L439
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L436-L439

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

theorem Erdos274.PrimeOrder.sOrd_eleven_le : sOrd 11 ≤ 1 / 180 := by sorry
