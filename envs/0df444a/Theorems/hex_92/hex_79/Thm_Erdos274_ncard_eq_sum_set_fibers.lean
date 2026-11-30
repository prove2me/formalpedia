-- Prove2me | Theorems.hex_92.hex_79.Thm_Erdos274_ncard_eq_sum_set_fibers
-- name    : Erdos274.ncard_eq_sum_set_fibers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:24.419886+00:00
-- url     : https://prove2.me/theorems/92790be0-a7b8-4b08-81ce-fd0d405886a1
-- title:
--   Erdos274: ncard eq sum set fibers
-- statement:
--   Count a finite set by its fibres under a labelling map.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Counting/FiniteFibers.lean#L23-L35
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Counting/FiniteFibers.lean#L23-L35

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped BigOperators

theorem Erdos274.ncard_eq_sum_set_fibers {α β : Type*} [Finite α] [Fintype β]
    (S : Set α) (f : α → β) :
    S.ncard = ∑ b : β, (S ∩ {a | f a = b}).ncard := by sorry
