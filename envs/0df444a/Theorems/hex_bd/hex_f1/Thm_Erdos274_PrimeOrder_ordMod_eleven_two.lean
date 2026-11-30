-- Prove2me | Theorems.hex_bd.hex_f1.Thm_Erdos274_PrimeOrder_ordMod_eleven_two
-- name    : Erdos274.PrimeOrder.ordMod_eleven_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:43.975196+00:00
-- url     : https://prove2.me/theorems/bdf16b68-bac7-4d9f-ba7e-329d73945afb
-- title:
--   Prime Order: ord Mod eleven two
-- statement:
--   The Prime Order construction uses the ord Mod eleven two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L419-L420
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L419-L420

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

theorem Erdos274.PrimeOrder.ordMod_eleven_two : ordMod 11 2 = 10 := by sorry
