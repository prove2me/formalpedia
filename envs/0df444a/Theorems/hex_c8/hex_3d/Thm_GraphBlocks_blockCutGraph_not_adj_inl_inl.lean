-- Prove2me | Theorems.hex_c8.hex_3d.Thm_GraphBlocks_blockCutGraph_not_adj_inl_inl
-- name    : GraphBlocks.blockCutGraph_not_adj_inl_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:36:14.63313+00:00
-- url     : https://prove2.me/theorems/c83d037d-36b0-56be-8175-7ab586fd9982
-- title:
--   Graph Blocks: block Cut Graph not adj inl inl
-- statement:
--   The Graph Blocks construction uses the block Cut Graph not adj inl inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L478-L480
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L478-L480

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

theorem GraphBlocks.blockCutGraph_not_adj_inl_inl (B B' : {B : Set V // IsBlock G B}) :
    ¬ (blockCutGraph G).Adj (Sum.inl B) (Sum.inl B') := by sorry
