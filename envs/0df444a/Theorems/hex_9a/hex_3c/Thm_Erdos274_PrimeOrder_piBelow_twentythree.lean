-- Prove2me | Theorems.hex_9a.hex_3c.Thm_Erdos274_PrimeOrder_piBelow_twentythree
-- name    : Erdos274.PrimeOrder.piBelow_twentythree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:21.368804+00:00
-- url     : https://prove2.me/theorems/9a3c454a-585f-547e-b76a-8b3a67be2478
-- title:
--   Prime Order: pi Below twentythree
-- statement:
--   The Prime Order construction uses the pi Below twentythree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L578-L580
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L578-L580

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

theorem Erdos274.PrimeOrder.piBelow_twentythree : piBelow 23 = 323323 / 55296 := by sorry
