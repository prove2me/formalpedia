-- Prove2me | Theorems.hex_85.hex_62.Thm_GraphBlocks_blockCutGraph_exists_block
-- name    : GraphBlocks.blockCutGraph_exists_block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:56:39.143786+00:00
-- url     : https://prove2.me/theorems/8562c989-034d-5dd9-9618-ae27a2ed7288
-- title:
--   Graph Blocks: block Cut Graph exists block
-- statement:
--   The Graph Blocks construction uses the block Cut Graph exists block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L507-L514
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L507-L514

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

theorem GraphBlocks.blockCutGraph_exists_block [Finite V]
    (X : {B : Set V // IsBlock G B} ⊕ {v : V // IsCutVertex G v}) :
    ∃ B : {B : Set V // IsBlock G B}, ∃ z ∈ B.1, (blockCutGraph G).Reachable X (Sum.inl B) := by sorry
