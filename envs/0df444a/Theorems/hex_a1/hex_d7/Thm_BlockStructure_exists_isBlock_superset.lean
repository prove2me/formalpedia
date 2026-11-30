-- Prove2me | Theorems.hex_a1.hex_d7.Thm_BlockStructure_exists_isBlock_superset
-- name    : BlockStructure.exists_isBlock_superset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:10:37.000732+00:00
-- url     : https://prove2.me/theorems/a1d7357b-4baf-58da-948c-f08216cff026
-- title:
--   Block Structure: exists is Block superset
-- statement:
--   Every nonseparable vertex set is contained in a block.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L68-L70
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L68-L70

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_6c.hex_d8.Thm_GraphBlocks_exists_isBlock_superset

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)

theorem BlockStructure.exists_isBlock_superset [Finite V] {S : Set V} (hS : IsNonseparable G S) :
    ∃ B : Set V, IsBlock G B ∧ S ⊆ B := by sorry
