-- Prove2me | Theorems.hex_6c.hex_d8.Thm_GraphBlocks_exists_isBlock_superset
-- name    : GraphBlocks.exists_isBlock_superset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:36:05.100343+00:00
-- url     : https://prove2.me/theorems/6cd89214-2004-5d4d-ba07-9b0cd2d360b0
-- title:
--   Graph Blocks: exists is Block superset
-- statement:
--   Every nonseparable vertex set is contained in a block.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L416-L418
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L416-L418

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

theorem GraphBlocks.exists_isBlock_superset [Finite V] {S : Set V} (hS : IsNonseparable G S) :
    ∃ B : Set V, IsBlock G B ∧ S ⊆ B := by sorry
