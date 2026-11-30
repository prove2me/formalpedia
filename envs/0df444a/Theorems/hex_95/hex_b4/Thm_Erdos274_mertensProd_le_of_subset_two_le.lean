-- Prove2me | Theorems.hex_95.hex_b4.Thm_Erdos274_mertensProd_le_of_subset_two_le
-- name    : Erdos274.mertensProd_le_of_subset_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:50:59.512167+00:00
-- url     : https://prove2.me/theorems/95b443de-2a69-4d11-9e19-ad9f5d37f7f8
-- title:
--   Erdos274: mertens Prod le of subset two le
-- statement:
--   The Erdos274 construction uses the mertens Prod le of subset two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L62-L74
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean#L62-L74

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.mertensProd_le_of_subset_two_le {Q Q' : Finset ℕ} (hQ' : ∀ q ∈ Q', 2 ≤ q)
    (hsub : Q ⊆ Q') : mertensProd Q ≤ mertensProd Q' := by sorry
