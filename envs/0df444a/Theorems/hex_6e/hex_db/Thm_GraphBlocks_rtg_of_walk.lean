-- Prove2me | Theorems.hex_6e.hex_db.Thm_GraphBlocks_rtg_of_walk
-- name    : GraphBlocks.rtg_of_walk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:29:40.46403+00:00
-- url     : https://prove2.me/theorems/6edb483d-0e1e-5716-b954-513bd8201760
-- title:
--   Graph Blocks: rtg of walk
-- statement:
--   The Graph Blocks construction uses the rtg of walk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L130-L140
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L130-L140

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

theorem GraphBlocks.rtg_of_walk {U : Set V} {a b : V} (p : G.Walk a b) (hU : ∀ z ∈ p.support, z ∈ U) :
    ∀ y ∈ p.support, Relation.ReflTransGen (adjIn G U) y b := by sorry
