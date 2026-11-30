-- Prove2me | Theorems.hex_ca.hex_8a.Thm_BlockStructure_exists_unique_block_of_adj
-- name    : BlockStructure.exists_unique_block_of_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:33:13.829226+00:00
-- url     : https://prove2.me/theorems/ca8ab6f5-60af-5bd9-89dc-db7e69c5d498
-- title:
--   Block Structure: exists unique block of adj
-- statement:
--   Every edge lies in exactly one block.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L58-L60
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L58-L60

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_6a.hex_c1.Thm_GraphBlocks_exists_unique_block_of_adj

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)

theorem BlockStructure.exists_unique_block_of_adj [Finite V] {u v : V} (h : G.Adj u v) :
    ∃! B : Set V, IsBlock G B ∧ u ∈ B ∧ v ∈ B := by sorry
