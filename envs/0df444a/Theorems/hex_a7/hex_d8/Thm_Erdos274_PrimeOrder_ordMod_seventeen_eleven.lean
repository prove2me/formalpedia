-- Prove2me | Theorems.hex_a7.hex_d8.Thm_Erdos274_PrimeOrder_ordMod_seventeen_eleven
-- name    : Erdos274.PrimeOrder.ordMod_seventeen_eleven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:22.523274+00:00
-- url     : https://prove2.me/theorems/a7d88e9a-13b9-4638-8467-3daf5c248cee
-- title:
--   Prime Order: ord Mod seventeen eleven
-- statement:
--   The Prime Order construction uses the ord Mod seventeen eleven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L490-L491
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L490-L491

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

theorem Erdos274.PrimeOrder.ordMod_seventeen_eleven : ordMod 17 11 = 16 := by sorry
