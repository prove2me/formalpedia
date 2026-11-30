-- Prove2me | Theorems.hex_ad.hex_97.Thm_Erdos274_ncard_eq_sum_fiber_ncard
-- name    : Erdos274.ncard_eq_sum_fiber_ncard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:17.526969+00:00
-- url     : https://prove2.me/theorems/ad97dbc7-7f6f-52a8-837a-6c6a6a0e0c21
-- title:
--   Erdos274: ncard eq sum fiber ncard
-- statement:
--   Counting a set fiberwise over the quotient `G ⧸ K`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L93-L96
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L93-L96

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

theorem Erdos274.ncard_eq_sum_fiber_ncard (S : Set G) (K : Subgroup G) [Fintype (G ⧸ K)] :
    S.ncard = ∑ c : G ⧸ K, (S ∩ QuotientGroup.mk ⁻¹' {c}).ncard := by sorry
