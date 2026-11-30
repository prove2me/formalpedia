-- Prove2me | Theorems.hex_b9.hex_9b.Thm_Erdos274_PrimeOrder_ordMod_thirtyone_two
-- name    : Erdos274.PrimeOrder.ordMod_thirtyone_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:46.520305+00:00
-- url     : https://prove2.me/theorems/b99bef00-103b-4fcc-a85d-ccd9c7db9bf0
-- title:
--   Prime Order: ord Mod thirtyone two
-- statement:
--   The Prime Order construction uses the ord Mod thirtyone two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L645-L646
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L645-L646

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

theorem Erdos274.PrimeOrder.ordMod_thirtyone_two : ordMod 31 2 = 5 := by sorry
