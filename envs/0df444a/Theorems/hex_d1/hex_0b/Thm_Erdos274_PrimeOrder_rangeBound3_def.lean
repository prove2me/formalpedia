-- Prove2me | Theorems.hex_d1.hex_0b.Thm_Erdos274_PrimeOrder_rangeBound3_def
-- name    : Erdos274.PrimeOrder.rangeBound3_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:24:59.92619+00:00
-- url     : https://prove2.me/theorems/d10b8b0d-946d-4308-be0b-25567595dd09
-- title:
--   Prime Order: range Bound3 def
-- statement:
--   The Prime Order construction uses the range Bound3 def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L310-L312
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L310-L312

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

theorem Erdos274.PrimeOrder.rangeBound3_def (a b : ℕ) :
    rangeBound3 a b = ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 3)⁻¹) (((a : ℚ) + 1)⁻¹) := by sorry
