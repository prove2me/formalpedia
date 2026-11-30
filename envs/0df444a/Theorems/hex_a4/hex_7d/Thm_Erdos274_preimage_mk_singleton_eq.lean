-- Prove2me | Theorems.hex_a4.hex_7d.Thm_Erdos274_preimage_mk_singleton_eq
-- name    : Erdos274.preimage_mk_singleton_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:18.137597+00:00
-- url     : https://prove2.me/theorems/a47dd415-0282-4f54-8204-28aaebedd6f1
-- title:
--   Erdos274: preimage mk singleton eq
-- statement:
--   The fiber of the quotient map over `mk z` is the coset `z • Q`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L133-L136
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L133-L136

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

theorem Erdos274.preimage_mk_singleton_eq (Q : Subgroup G) (z : G) :
    (QuotientGroup.mk ⁻¹' {(z : G ⧸ Q)} : Set G) = z • (Q : Set G) := by sorry
