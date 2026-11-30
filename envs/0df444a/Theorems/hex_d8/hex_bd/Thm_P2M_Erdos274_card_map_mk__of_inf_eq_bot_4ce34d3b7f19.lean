-- Prove2me | Theorems.hex_d8.hex_bd.Thm_P2M_Erdos274_card_map_mk__of_inf_eq_bot_4ce34d3b7f19
-- name    : P2M_Erdos274_card_map_mk__of_inf_eq_bot_4ce34d3b7f19
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:20.000272+00:00
-- url     : https://prove2.me/theorems/d8bd31bc-4c73-40c6-95c0-d149a0f8eab8
-- title:
--   P2 M Erdos274 card map mk  of inf eq bot 4ce34d3b7f19: P2 M Erdos274 card map mk  of inf eq bot 4ce34d3b7f19
-- statement:
--   If `L ⊓ P = ⊥`, the quotient map `G → G ⧸ P` embeds `L`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L102-L106
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L102-L106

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

theorem P2M_Erdos274_card_map_mk__of_inf_eq_bot_4ce34d3b7f19 {L P : Subgroup G} [P.Normal] (h : L ⊓ P = ⊥) :
    Nat.card (L.map (QuotientGroup.mk' P)) = Nat.card L := by sorry

alias «Erdos274».«card_map_mk'_of_inf_eq_bot» := P2M_Erdos274_card_map_mk__of_inf_eq_bot_4ce34d3b7f19
