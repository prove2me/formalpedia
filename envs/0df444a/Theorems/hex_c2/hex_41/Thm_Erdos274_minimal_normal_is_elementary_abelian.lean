-- Prove2me | Theorems.hex_c2.hex_41.Thm_Erdos274_minimal_normal_is_elementary_abelian
-- name    : Erdos274.minimal_normal_is_elementary_abelian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:50.628738+00:00
-- url     : https://prove2.me/theorems/c24110e5-7398-4437-aa68-7dbf8deae039
-- title:
--   Erdos274: minimal normal is elementary abelian
-- statement:
--   A minimal nontrivial normal subgroup of a finite solvable group is an
--   elementary abelian `p`-group: it is commutative, has prime exponent, and has
--   prime-power cardinality with positive exponent.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L66-L129
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L66-L129

module
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
set_option autoImplicit true
@[expose] public section
public section
open scoped IsMulCommutative
open Erdos274

theorem Erdos274.minimal_normal_is_elementary_abelian
    {G : Type*} [Group G] [Group.IsSolvable G]
    {M : Subgroup G} [Finite M] (hMn : M.Normal) (hMne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≤ M → N = M) :
    ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ Nat.card M = p ^ a ∧
      IsMulCommutative M ∧ ∀ x : M, x ^ p = 1 := by sorry
