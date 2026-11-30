-- Prove2me | Theorems.hex_60.hex_eb.Thm_Erdos274_PrimeOrder_lambdaBelow_seven
-- name    : Erdos274.PrimeOrder.lambdaBelow_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:29.179505+00:00
-- url     : https://prove2.me/theorems/60eb06f7-6e1b-4f33-9b34-701cbc76d630
-- title:
--   Prime Order: lambda Below seven
-- statement:
--   `λ₇ = (2/3)(3/4)(5/6) = 5/12`, the down-set constant at `p = 7`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L399-L401
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L399-L401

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

theorem Erdos274.PrimeOrder.lambdaBelow_seven : lambdaBelow 7 = 5 / 12 := by sorry
