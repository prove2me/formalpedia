-- Prove2me | Theorems.hex_6d.hex_9e.Thm_GraphBlocks_blockCutGraph_not_adj_inr_inr
-- name    : GraphBlocks.blockCutGraph_not_adj_inr_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:36:20.308943+00:00
-- url     : https://prove2.me/theorems/6d9eae71-800a-548e-b714-ebfe1d9ee128
-- title:
--   Graph Blocks: block Cut Graph not adj inr inr
-- statement:
--   The Graph Blocks construction uses the block Cut Graph not adj inr inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L482-L484
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L482-L484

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

theorem GraphBlocks.blockCutGraph_not_adj_inr_inr (c c' : {v : V // IsCutVertex G v}) :
    ¬ (blockCutGraph G).Adj (Sum.inr c) (Sum.inr c') := by sorry
