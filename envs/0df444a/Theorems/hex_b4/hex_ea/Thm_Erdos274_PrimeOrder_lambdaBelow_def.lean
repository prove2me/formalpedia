-- Prove2me | Theorems.hex_b4.hex_ea.Thm_Erdos274_PrimeOrder_lambdaBelow_def
-- name    : Erdos274.PrimeOrder.lambdaBelow_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:55.678955+00:00
-- url     : https://prove2.me/theorems/b4ea84b9-8713-47da-8318-322390ed0054
-- title:
--   Prime Order: lambda Below def
-- statement:
--   The Prime Order construction uses the lambda Below def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L78-L79
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L78-L79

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

theorem Erdos274.PrimeOrder.lambdaBelow_def (p : ℕ) :
    lambdaBelow p = ∏ q ∈ p.primesBelow, (q : ℚ) / (q + 1) := by sorry
