-- Prove2me | Theorems.hex_b2.hex_b6.Thm_GraphBlocks_IsNonseparable_union_path
-- name    : GraphBlocks.IsNonseparable.union_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:49:09.913575+00:00
-- url     : https://prove2.me/theorems/b2b6e073-5b6c-5ef8-a2ac-4d47141675fc
-- title:
--   Is Nonseparable: union path
-- statement:
--   **Ear lemma.** Adding a path between two distinct vertices of a nonseparable set keeps it
--   nonseparable.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L243-L275
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L243-L275

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}

theorem GraphBlocks.IsNonseparable.union_path [Finite V] {S : Set V} (hS : IsNonseparable G S) {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (p : G.Walk a b) (hp : p.IsPath) :
    IsNonseparable G (S ∪ {z | z ∈ p.support}) := by sorry
