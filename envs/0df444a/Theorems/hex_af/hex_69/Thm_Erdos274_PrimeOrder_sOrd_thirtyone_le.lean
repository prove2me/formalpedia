-- Prove2me | Theorems.hex_af.hex_69.Thm_Erdos274_PrimeOrder_sOrd_thirtyone_le
-- name    : Erdos274.PrimeOrder.sOrd_thirtyone_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:19.037931+00:00
-- url     : https://prove2.me/theorems/af693b95-b5ac-44d0-8cf0-8540492567ef
-- title:
--   Prime Order: s Ord thirtyone le
-- statement:
--   `S₃₁ < 1/32 + 1/125 + 1/7000`, the constant of `cePrime_thirtyone`.  The
--   two small orders here are `ord₃₁ 2 = 5` and `ord₃₁ 5 = 3`, giving the leading
--   `1/32 + 1/125`; the remaining eight orders are all at least `10`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L685-L690
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L685-L690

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

theorem Erdos274.PrimeOrder.sOrd_thirtyone_le : sOrd 31 ≤ 1 / 32 + 1 / 125 + 1 / 7000 := by sorry
