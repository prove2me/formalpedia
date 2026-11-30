-- Prove2me | Theorems.hex_7a.hex_64.Thm_Erdos274_isSimpleGroup_quotient_of_maximal_normal
-- name    : Erdos274.isSimpleGroup_quotient_of_maximal_normal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:47.586797+00:00
-- url     : https://prove2.me/theorems/7a6479d3-a462-4dc7-b823-4f2bea305221
-- title:
--   Erdos274: is Simple Group quotient of maximal normal
-- statement:
--   The quotient by a maximal proper normal subgroup is simple.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MaximalNormal.lean#L43-L73
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MaximalNormal.lean#L43-L73

module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Fintype.Powerset
public import Definitions.hex_da.hex_a8.Def_Erdos274_FiniteGroup_MaximalNormal
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u

theorem Erdos274.isSimpleGroup_quotient_of_maximal_normal {G : Type u} [Group G]
    {L : Subgroup G} [L.Normal] (hne : L ≠ ⊤)
    (hmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → L ≤ N → N = L) :
    IsSimpleGroup (G ⧸ L) := by sorry
