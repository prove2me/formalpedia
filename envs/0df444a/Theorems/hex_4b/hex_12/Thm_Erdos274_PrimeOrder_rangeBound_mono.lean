-- Prove2me | Theorems.hex_4b.hex_12.Thm_Erdos274_PrimeOrder_rangeBound_mono
-- name    : Erdos274.PrimeOrder.rangeBound_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:16.0972+00:00
-- url     : https://prove2.me/theorems/4b12be1d-614d-4631-8bfe-8e7771abac5b
-- title:
--   Prime Order: range Bound mono
-- statement:
--   One certificate for a whole range: widening the index set and relaxing the
--   cut-off both only increase the bound.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L255-L269
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L255-L269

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

theorem Erdos274.PrimeOrder.rangeBound_mono {a b p : ℕ} (hap : a ≤ p) (hpb : p ≤ b) :
    rangeBound p p ≤ rangeBound a b := by sorry
