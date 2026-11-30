-- Prove2me | Theorems.hex_af.hex_a3.Thm_Erdos274_PrimeOrder_ordMod_eleven_seven
-- name    : Erdos274.PrimeOrder.ordMod_eleven_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:49.726283+00:00
-- url     : https://prove2.me/theorems/afa3cfdb-be15-4760-ba18-0db7c2cbb734
-- title:
--   Prime Order: ord Mod eleven seven
-- statement:
--   The Prime Order construction uses the ord Mod eleven seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L428-L429
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L428-L429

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

theorem Erdos274.PrimeOrder.ordMod_eleven_seven : ordMod 11 7 = 10 := by sorry
