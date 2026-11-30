-- Prove2me | Theorems.hex_4c.hex_f9.Thm_Erdos274_Group_ExactCovering_part_ne_top_of_one_lt_card
-- name    : Erdos274.Group.ExactCovering.part_ne_top_of_one_lt_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:18.913178+00:00
-- url     : https://prove2.me/theorems/4cf96737-c578-4aab-9583-9cf37b6ded6c
-- title:
--   Exact Covering: part ne top of one lt card
-- statement:
--   Every part in a nontrivial exact cover is a proper subgroup.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/FiniteIndex.lean#L227-L237
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/FiniteIndex.lean#L227-L237

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.Linarith
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)

theorem Erdos274.Group.ExactCovering.part_ne_top_of_one_lt_card (hι : 1 < Fintype.card ι) (i : ι) :
    P.parts i ≠ ⊤ := by sorry
