-- Prove2me | Theorems.hex_77.hex_d3.Thm_Erdos274_PrimeOrder_rangeBound_def
-- name    : Erdos274.PrimeOrder.rangeBound_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:01.949515+00:00
-- url     : https://prove2.me/theorems/77d3cd8a-3d05-4614-8cb0-b226bd6dec67
-- title:
--   Prime Order: range Bound def
-- statement:
--   The Prime Order construction uses the range Bound def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L218-L220
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L218-L220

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

theorem Erdos274.PrimeOrder.rangeBound_def (a b : ℕ) :
    rangeBound a b = ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 2)⁻¹) (((a : ℚ) + 1)⁻¹) := by sorry
