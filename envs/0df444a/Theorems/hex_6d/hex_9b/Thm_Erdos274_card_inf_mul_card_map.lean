-- Prove2me | Theorems.hex_6d.hex_9b.Thm_Erdos274_card_inf_mul_card_map
-- name    : Erdos274.card_inf_mul_card_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:54.128119+00:00
-- url     : https://prove2.me/theorems/6d9b4def-4518-4cd8-b67d-7b91b0620a94
-- title:
--   Erdos274: card inf mul card map
-- statement:
--   For subgroups `H, K` with `K` normal, `|H ⊓ K| * |π_K(H)| = |H|`,
--   where `π_K : G → G ⧸ K` is the quotient map.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L45-L62
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L45-L62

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

theorem Erdos274.card_inf_mul_card_map (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊓ K : Subgroup G) * Nat.card (H.map (QuotientGroup.mk' K)) =
      Nat.card H := by sorry
