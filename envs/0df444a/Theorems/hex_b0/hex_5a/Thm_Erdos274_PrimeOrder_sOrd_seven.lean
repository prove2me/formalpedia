-- Prove2me | Theorems.hex_b0.hex_5a.Thm_Erdos274_PrimeOrder_sOrd_seven
-- name    : Erdos274.PrimeOrder.sOrd_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:28.037209+00:00
-- url     : https://prove2.me/theorems/b05a8b73-3974-4598-bd94-fe3d82a16f84
-- title:
--   Prime Order: s Ord seven
-- statement:
--   `S₇ = 1/8 + 1/729 + 1/15625`, exactly the constant of `not_cePrime_seven`
--   and of `eucCriterion_seven`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L394-L396
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L394-L396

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

theorem Erdos274.PrimeOrder.sOrd_seven : sOrd 7 = 1 / 8 + 1 / 729 + 1 / 15625 := by sorry
