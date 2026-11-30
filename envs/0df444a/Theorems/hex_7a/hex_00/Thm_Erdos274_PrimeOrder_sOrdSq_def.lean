-- Prove2me | Theorems.hex_7a.hex_00.Thm_Erdos274_PrimeOrder_sOrdSq_def
-- name    : Erdos274.PrimeOrder.sOrdSq_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:56.353085+00:00
-- url     : https://prove2.me/theorems/7a00b596-1a29-4aa9-bd91-1abb16ed2ca3
-- title:
--   Prime Order: s Ord Sq def
-- statement:
--   The Prime Order construction uses the s Ord Sq def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L75-L76
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L75-L76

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

theorem Erdos274.PrimeOrder.sOrdSq_def (p : ℕ) :
    sOrdSq p = ∑ q ∈ p.primesBelow, ((q : ℚ) ^ (2 * ordMod p q))⁻¹ := by sorry
