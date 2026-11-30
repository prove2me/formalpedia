-- Prove2me | Theorems.hex_d2.hex_0c.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_seventeen
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_seventeen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:57.294835+00:00
-- url     : https://prove2.me/theorems/d20c3d04-5ee5-40cc-980c-12ef7f16e4fb
-- title:
--   Prime Order: ord Mod thirtyone seventeen
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone seventeen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L663-L664
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L663-L664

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_seventeen : ordMod 31 17 = 30 := by sorry
