-- Prove2me | Theorems.hex_b3.hex_ab.Thm_BlockStructure_isCutVertex_iff
-- name    : BlockStructure.isCutVertex_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:41:43.592014+00:00
-- url     : https://prove2.me/theorems/b3abc77f-a03d-404f-8c25-423c7a8a23b9
-- title:
--   Block Structure: is Cut Vertex iff
-- statement:
--   A vertex is a cut vertex if and only if it lies in two distinct blocks.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L73-L75
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L73-L75

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_ca.hex_e1.Thm_GraphBlocks_isCutVertex_iff

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)

theorem BlockStructure.isCutVertex_iff [Finite V] (v : V) :
    IsCutVertex G v ↔ ∃ B B' : Set V, IsBlock G B ∧ IsBlock G B' ∧ B ≠ B' ∧ v ∈ B ∧ v ∈ B' := by sorry
