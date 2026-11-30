-- Prove2me | Theorems.hex_b9.hex_95.Thm_GraphBlocks_IsBlock_support_subset
-- name    : GraphBlocks.IsBlock.support_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:50:20.615549+00:00
-- url     : https://prove2.me/theorems/b99582ce-52e1-5827-b4dd-27cff70463b9
-- title:
--   Is Block: support subset
-- statement:
--   A path whose endpoints are distinct vertices of a block lies in the block.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L308-L313
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L308-L313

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

theorem GraphBlocks.IsBlock.support_subset [Finite V] {B : Set V} (hB : IsBlock G B) {a b : V} (ha : a ∈ B)
    (hb : b ∈ B) (hab : a ≠ b) (p : G.Walk a b) (hp : p.IsPath) : ∀ z ∈ p.support, z ∈ B := by sorry
