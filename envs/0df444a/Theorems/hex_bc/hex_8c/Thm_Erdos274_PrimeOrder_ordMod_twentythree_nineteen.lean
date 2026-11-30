-- Prove2me | Theorems.hex_bc.hex_8c.Thm_Erdos274_PrimeOrder_ordMod_twentythree_nineteen
-- name    : Erdos274.PrimeOrder.ordMod_twentythree_nineteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:14.443219+00:00
-- url     : https://prove2.me/theorems/bc8c2635-07bf-5e70-97d1-23d6f073909a
-- title:
--   Prime Order: ord Mod twentythree nineteen
-- statement:
--   The Prime Order construction uses the ord Mod twentythree nineteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L575-L576
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L575-L576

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

theorem Erdos274.PrimeOrder.ordMod_twentythree_nineteen : ordMod 23 19 = 22 := by sorry
