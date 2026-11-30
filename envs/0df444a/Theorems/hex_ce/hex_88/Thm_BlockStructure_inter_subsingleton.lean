-- Prove2me | Theorems.hex_ce.hex_88.Thm_BlockStructure_inter_subsingleton
-- name    : BlockStructure.inter_subsingleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:33:08.050786+00:00
-- url     : https://prove2.me/theorems/ce8875e5-6372-5585-a020-729620f3a2b2
-- title:
--   Block Structure: inter subsingleton
-- statement:
--   Two distinct blocks share at most one vertex.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L63-L65
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L63-L65

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_bf.hex_cc.Thm_GraphBlocks_inter_subsingleton

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)

theorem BlockStructure.inter_subsingleton [Finite V] {B B' : Set V} (hB : IsBlock G B) (hB' : IsBlock G B')
    (hne : B ≠ B') : (B ∩ B').Subsingleton := by sorry
