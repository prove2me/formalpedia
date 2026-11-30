-- Prove2me | Theorems.hex_6d.hex_10.Thm_Erdos274_PrimeOrder_sOrd_nineteen_le
-- name    : Erdos274.PrimeOrder.sOrd_nineteen_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:56.571207+00:00
-- url     : https://prove2.me/theorems/6d10b391-a297-48f2-a799-dea0ec9ebc8f
-- title:
--   Prime Order: s Ord nineteen le
-- statement:
--   `S₁₉ < 1/270`, the constant of `cePrime_nineteen`.  The two small orders
--   `ord₁₉ 7 = ord₁₉ 11 = 3` carry almost all of the mass.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L543-L547
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L543-L547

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

theorem Erdos274.PrimeOrder.sOrd_nineteen_le : sOrd 19 ≤ 1 / 270 := by sorry
