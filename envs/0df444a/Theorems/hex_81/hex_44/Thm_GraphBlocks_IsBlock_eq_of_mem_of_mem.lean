-- Prove2me | Theorems.hex_81.hex_44.Thm_GraphBlocks_IsBlock_eq_of_mem_of_mem
-- name    : GraphBlocks.IsBlock.eq_of_mem_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:24:24.429075+00:00
-- url     : https://prove2.me/theorems/81443c27-3770-5ba1-b74b-e9d405f90df7
-- title:
--   Is Block: eq of mem of mem
-- statement:
--   The Is Block construction uses the eq of mem of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L288-L291
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L288-L291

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
variable {G}

theorem GraphBlocks.IsBlock.eq_of_mem_of_mem [Finite V] {B B' : Set V} (hB : IsBlock G B)
    (hB' : IsBlock G B') {x y : V} (hx : x ∈ B) (hx' : x ∈ B') (hy : y ∈ B) (hy' : y ∈ B')
    (hxy : x ≠ y) : B = B' := by sorry
