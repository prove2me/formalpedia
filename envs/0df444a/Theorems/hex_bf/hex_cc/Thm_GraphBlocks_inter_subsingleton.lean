-- Prove2me | Theorems.hex_bf.hex_cc.Thm_GraphBlocks_inter_subsingleton
-- name    : GraphBlocks.inter_subsingleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:35:44.597805+00:00
-- url     : https://prove2.me/theorems/bfcca71e-6e41-5d64-8695-f845aa6587a3
-- title:
--   Graph Blocks: inter subsingleton
-- statement:
--   Two distinct blocks share at most one vertex.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L409-L413
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L409-L413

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

theorem GraphBlocks.inter_subsingleton [Finite V] {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B')
    (hne : B ≠ B') : (B ∩ B').Subsingleton := by sorry
