-- Prove2me | Theorems.hex_c8.hex_8c.Thm_GraphBlocks_blockCutGraph_reachable_of_mem
-- name    : GraphBlocks.blockCutGraph_reachable_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:56:01.307022+00:00
-- url     : https://prove2.me/theorems/c88c4739-d5d9-5aec-9b4c-5e375009e181
-- title:
--   Graph Blocks: block Cut Graph reachable of mem
-- statement:
--   The Graph Blocks construction uses the block Cut Graph reachable of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L486-L494
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L486-L494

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

theorem GraphBlocks.blockCutGraph_reachable_of_mem [Finite V] (B B' : {B : Set V // IsBlock G B}) {x : V}
    (hx : x ∈ B.1) (hx' : x ∈ B'.1) :
    (blockCutGraph G).Reachable (Sum.inl B) (Sum.inl B') := by sorry
