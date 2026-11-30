-- Prove2me | Theorems.hex_bf.hex_8f.Thm_Erdos274_false_of_nontrivial_normal_subgroup_in_all_parts
-- name    : Erdos274.false_of_nontrivial_normal_subgroup_in_all_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:24.512082+00:00
-- url     : https://prove2.me/theorems/bf8fc9e3-f579-58ac-a3d4-78a89cea8310
-- title:
--   Erdos274: false of nontrivial normal subgroup in all parts
-- statement:
--   Minimality rules out a nontrivial normal subgroup contained in every part:
--   the covering would descend to a smaller solvable quotient with the same
--   indices.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Minimality.lean#L43-L66
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Minimality.lean#L43-L66

module
public import Definitions.hex_b3.hex_39.Def_Erdos274_Statements
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u v

theorem Erdos274.false_of_nontrivial_normal_subgroup_in_all_parts
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] {ι : Type v} [Fintype ι]
    (C : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι)
    (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hmin : AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G))
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hfull : ∀ i, N ≤ C.parts i) :
  False := by sorry
