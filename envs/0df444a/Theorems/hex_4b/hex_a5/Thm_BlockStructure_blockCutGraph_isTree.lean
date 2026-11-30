-- Prove2me | Theorems.hex_4b.hex_a5.Thm_BlockStructure_blockCutGraph_isTree
-- name    : BlockStructure.blockCutGraph_isTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:03:03.311831+00:00
-- url     : https://prove2.me/theorems/4ba5cec6-46a0-562d-87b9-99fe041363a4
-- title:
--   Block Structure: block Cut Graph is Tree
-- statement:
--   The block–cut graph of a finite connected graph is a tree.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L78-L79
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L78-L79

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_9d.hex_27.Thm_GraphBlocks_blockCutGraph_isTree

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)

theorem BlockStructure.blockCutGraph_isTree [Finite V] (hconn : G.Connected) : (blockCutGraph G).IsTree := by sorry
