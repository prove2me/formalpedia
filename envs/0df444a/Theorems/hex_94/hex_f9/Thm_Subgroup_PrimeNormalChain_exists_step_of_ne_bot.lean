-- Prove2me | Theorems.hex_94.hex_f9.Thm_Subgroup_PrimeNormalChain_exists_step_of_ne_bot
-- name    : Subgroup.PrimeNormalChain.exists_step_of_ne_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:48.209604+00:00
-- url     : https://prove2.me/theorems/94f9995b-9227-52a0-8b9d-fde772f31537
-- title:
--   Prime Normal Chain: exists step of ne bot
-- statement:
--   A chain ending at a nontrivial subgroup starts with a step.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L93-L99
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L93-L99

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
open Subgroup.PrimeNormalChain

theorem Subgroup.PrimeNormalChain.exists_step_of_ne_bot {G : Type u} [Group G] {H : Subgroup G}
    (c : PrimeNormalChain H) (h : H ≠ ⊥) :
    ∃ K, K ≤ H ∧ (K.subgroupOf H).Normal ∧ (K.relIndex H).Prime ∧
      PrimeNormalChain K := by sorry
