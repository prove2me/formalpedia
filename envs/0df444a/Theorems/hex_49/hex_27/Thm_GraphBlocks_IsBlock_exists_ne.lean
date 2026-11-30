-- Prove2me | Theorems.hex_49.hex_27.Thm_GraphBlocks_IsBlock_exists_ne
-- name    : GraphBlocks.IsBlock.exists_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:29:50.254604+00:00
-- url     : https://prove2.me/theorems/4927ccda-f0b1-5a86-9ceb-f0df4a1e2bfb
-- title:
--   Is Block: exists ne
-- statement:
--   A block containing `v` and different from another block containing `v` has another
--   vertex.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L295-L299
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L295-L299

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

theorem GraphBlocks.IsBlock.exists_ne {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B') (hne : B ≠ B')
    {v : V} (hv' : v ∈ B') : ∃ a ∈ B, a ≠ v := by sorry
