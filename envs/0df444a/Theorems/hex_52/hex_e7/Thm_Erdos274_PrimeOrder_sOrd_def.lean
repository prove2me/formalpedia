-- Prove2me | Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
-- name    : Erdos274.PrimeOrder.sOrd_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:57:31.767474+00:00
-- url     : https://prove2.me/theorems/52e7e268-3de7-4c35-8489-6d0e2c54a92d
-- title:
--   Prime Order: s Ord def
-- statement:
--   The Prime Order construction uses the s Ord def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L72-L73
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L72-L73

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

theorem Erdos274.PrimeOrder.sOrd_def (p : ℕ) :
    sOrd p = ∑ q ∈ p.primesBelow, ((q : ℚ) ^ ordMod p q)⁻¹ := by sorry
