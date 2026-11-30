-- Prove2me | Theorems.hex_9c.hex_04.Thm_Erdos274_PrimeOrder_ordMod_nineteen_thirteen
-- name    : Erdos274.PrimeOrder.ordMod_nineteen_thirteen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:46.890315+00:00
-- url     : https://prove2.me/theorems/9c041b0c-d467-5f27-9359-3900ac7a1140
-- title:
--   Prime Order: ord Mod nineteen thirteen
-- statement:
--   The Prime Order construction uses the ord Mod nineteen thirteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L528-L529
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L528-L529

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

theorem Erdos274.PrimeOrder.ordMod_nineteen_thirteen : ordMod 19 13 = 18 := by sorry
