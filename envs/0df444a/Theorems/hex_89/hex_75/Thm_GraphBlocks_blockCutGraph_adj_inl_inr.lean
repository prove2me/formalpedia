-- Prove2me | Theorems.hex_89.hex_75.Thm_GraphBlocks_blockCutGraph_adj_inl_inr
-- name    : GraphBlocks.blockCutGraph_adj_inl_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:23:49.448122+00:00
-- url     : https://prove2.me/theorems/89750d8f-f478-5441-a36d-ebdb1fd8be9b
-- title:
--   Graph Blocks: block Cut Graph adj inl inr
-- statement:
--   The Graph Blocks construction uses the block Cut Graph adj inl inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L473-L476
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L473-L476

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

theorem GraphBlocks.blockCutGraph_adj_inl_inr (B : {B : Set V // IsBlock G B})
    (c : {v : V // IsCutVertex G v}) :
    (blockCutGraph G).Adj (Sum.inl B) (Sum.inr c) ↔ c.1 ∈ B.1 := by sorry
