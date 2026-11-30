-- Prove2me | Theorems.hex_cb.hex_6a.Thm_Subgroup_PrimeNormalChain_comap_subtype
-- name    : Subgroup.PrimeNormalChain.comap_subtype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:44.167342+00:00
-- url     : https://prove2.me/theorems/cb6acdd9-d3a9-5db9-8850-11196b694285
-- title:
--   Prime Normal Chain: comap subtype
-- statement:
--   Restrict a chain ending at the subgroup `H` to a chain filling the whole
--   group `H`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L65-L90
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L65-L90

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
open Subgroup.PrimeNormalChain

theorem Subgroup.PrimeNormalChain.comap_subtype {G : Type u} [Group G] {H : Subgroup G}
    (c : PrimeNormalChain H) : PrimeNormalChain (⊤ : Subgroup H) := by sorry
