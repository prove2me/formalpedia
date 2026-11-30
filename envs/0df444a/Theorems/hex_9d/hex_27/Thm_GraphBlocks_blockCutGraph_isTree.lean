-- Prove2me | Theorems.hex_9d.hex_27.Thm_GraphBlocks_blockCutGraph_isTree
-- name    : GraphBlocks.blockCutGraph_isTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:36:25.331321+00:00
-- url     : https://prove2.me/theorems/9d27e954-42c3-53a5-8413-d2af1dbcb933
-- title:
--   Graph Blocks: block Cut Graph is Tree
-- statement:
--   The block–cut graph of a finite connected graph is a tree.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L574-L594
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L574-L594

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

theorem GraphBlocks.blockCutGraph_isTree [Finite V] (hconn : G.Connected) : (blockCutGraph G).IsTree := by sorry
