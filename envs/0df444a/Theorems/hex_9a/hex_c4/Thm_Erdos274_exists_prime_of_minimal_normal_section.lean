-- Prove2me | Theorems.hex_9a.hex_c4.Thm_Erdos274_exists_prime_of_minimal_normal_section
-- name    : Erdos274.exists_prime_of_minimal_normal_section
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:58.702636+00:00
-- url     : https://prove2.me/theorems/9ac4b67e-a05b-4acb-8a2a-538f25a8ed65
-- title:
--   Erdos274: exists prime of minimal normal section
-- statement:
--   **A minimal normal section is elementary abelian.**  Let `N < V` be normal
--   subgroups of a finite solvable group with no normal subgroup strictly between
--   them.  Then `V/N` is minimal normal in `G/N`, so for some prime `q` every
--   `v ∈ V` has `v^q ∈ N`, and `V` commutes modulo `N`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L135-L173
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L135-L173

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

theorem Erdos274.exists_prime_of_minimal_normal_section {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {N V : Subgroup G} [N.Normal] (hVn : V.Normal) (hNV : N < V)
    (hmin : ∀ V' : Subgroup G, V'.Normal → N < V' → V' ≤ V → V' = V) :
    ∃ q, q.Prime ∧ (∀ v ∈ V, v ^ q ∈ N) ∧
      ∀ v ∈ V, ∀ w ∈ V, (v : G ⧸ N) * w = w * v := by sorry
