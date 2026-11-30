-- Prove2me | Theorems.hex_be.hex_4d.Thm_GraphBlocks_blockCutGraph_reachable_of_walk
-- name    : GraphBlocks.blockCutGraph_reachable_of_walk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:56:23.13641+00:00
-- url     : https://prove2.me/theorems/be4d7e74-f883-523a-b110-cc24c46346e6
-- title:
--   Graph Blocks: block Cut Graph reachable of walk
-- statement:
--   The Graph Blocks construction uses the block Cut Graph reachable of walk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L496-L505
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L496-L505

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

theorem GraphBlocks.blockCutGraph_reachable_of_walk [Finite V] {x y : V} (p : G.Walk x y) :
    ∀ B B' : {B : Set V // IsBlock G B}, x ∈ B.1 → y ∈ B'.1 →
      (blockCutGraph G).Reachable (Sum.inl B) (Sum.inl B') := by sorry
