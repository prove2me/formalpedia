-- Prove2me | Theorems.hex_58.hex_5e.Thm_Erdos274_PrimeOrder_sOrd_twentythree_le
-- name    : Erdos274.PrimeOrder.sOrd_twentythree_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:20.136913+00:00
-- url     : https://prove2.me/theorems/585ec5cf-1711-430e-a4a6-77c75451201a
-- title:
--   Prime Order: s Ord twentythree le
-- statement:
--   `S₂₃ < 1/2000`, the constant of `cePrime_twentythree`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L586-L590
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L586-L590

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

theorem Erdos274.PrimeOrder.sOrd_twentythree_le : sOrd 23 ≤ 1 / 2000 := by sorry
