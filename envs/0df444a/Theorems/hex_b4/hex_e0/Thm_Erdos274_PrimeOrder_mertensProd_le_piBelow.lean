-- Prove2me | Theorems.hex_b4.hex_e0.Thm_Erdos274_PrimeOrder_mertensProd_le_piBelow
-- name    : Erdos274.PrimeOrder.mertensProd_le_piBelow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:52.82257+00:00
-- url     : https://prove2.me/theorems/b4e0ef33-ddad-54b7-a87f-812e702b6750
-- title:
--   Prime Order: mertens Prod le pi Below
-- statement:
--   The Prime Order construction uses the mertens Prod le pi Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L351-L354
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L351-L354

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

theorem Erdos274.PrimeOrder.mertensProd_le_piBelow {p : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hlt : ∀ q ∈ Q, q < p) : mertensProd Q ≤ piBelow p := by sorry
