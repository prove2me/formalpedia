-- Prove2me | Theorems.hex_68.hex_e9.Thm_Erdos274_PrimeOrder_ordMod_seven_two
-- name    : Erdos274.PrimeOrder.ordMod_seven_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:25:03.986969+00:00
-- url     : https://prove2.me/theorems/68e99443-304f-4262-9762-5ae3e64162ad
-- title:
--   Prime Order: ord Mod seven two
-- statement:
--   The Prime Order construction uses the ord Mod seven two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L379-L380
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L379-L380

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

theorem Erdos274.PrimeOrder.ordMod_seven_two : ordMod 7 2 = 3 := by sorry
