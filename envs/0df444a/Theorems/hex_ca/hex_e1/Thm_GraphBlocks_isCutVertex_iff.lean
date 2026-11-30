-- Prove2me | Theorems.hex_ca.hex_e1.Thm_GraphBlocks_isCutVertex_iff
-- name    : GraphBlocks.isCutVertex_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:23:48.628327+00:00
-- url     : https://prove2.me/theorems/cae19aa1-2f1e-5f7a-9dbc-a67f24e7a79e
-- title:
--   Graph Blocks: is Cut Vertex iff
-- statement:
--   A vertex is a cut vertex if and only if it lies in two distinct blocks.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L421-L467
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L421-L467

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

theorem GraphBlocks.isCutVertex_iff [Finite V] (v : V) :
    IsCutVertex G v ↔ ∃ B B' : Set V, IsBlock G B ∧ IsBlock G B' ∧ B ≠ B' ∧ v ∈ B ∧ v ∈ B' := by sorry
