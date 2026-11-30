-- Prove2me | Theorems.hex_6a.hex_c1.Thm_GraphBlocks_exists_unique_block_of_adj
-- name    : GraphBlocks.exists_unique_block_of_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:31:06.938671+00:00
-- url     : https://prove2.me/theorems/6ac19cab-bf83-411b-849f-ec3dafd050a0
-- title:
--   Graph Blocks: exists unique block of adj
-- statement:
--   Every edge lies in exactly one block.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L400-L406
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L400-L406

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

theorem GraphBlocks.exists_unique_block_of_adj [Finite V] {u v : V} (h : G.Adj u v) :
    ∃! B : Set V, IsBlock G B ∧ u ∈ B ∧ v ∈ B := by sorry
