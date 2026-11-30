-- Prove2me | Theorems.hex_db.hex_30.Thm_GraphBlocks_sconn_union
-- name    : GraphBlocks.sconn_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:36:50.118849+00:00
-- url     : https://prove2.me/theorems/db303672-4729-584e-81ce-e52e34df040e
-- title:
--   Graph Blocks: sconn union
-- statement:
--   The Graph Blocks construction uses the sconn union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L74-L80
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L74-L80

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

theorem GraphBlocks.sconn_union {S T : Set V} (hS : SConn G S) (hT : SConn G T) (h : (S ∩ T).Nonempty) :
    SConn G (S ∪ T) := by sorry
