-- Prove2me | Theorems.hex_d9.hex_6c.Thm_Erdos274_biUnion_subtype_univ
-- name    : Erdos274.biUnion_subtype_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:08.804655+00:00
-- url     : https://prove2.me/theorems/d96c9bb7-f858-43e5-ae63-26bf2d2259ab
-- title:
--   Erdos274: bi Union subtype univ
-- statement:
--   A `Finset.biUnion` over the subtype of a finset equals the plain
--   `biUnion`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L152-L157
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L152-L157

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]

theorem Erdos274.biUnion_subtype_univ {κ : Type*} (J : Finset κ)
    (f : κ → Finset ℕ) [Fintype J] :
    (Finset.univ : Finset J).biUnion (fun j ↦ f j) = J.biUnion f := by sorry
