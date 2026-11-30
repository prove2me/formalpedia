-- Prove2me | Theorems.hex_cb.hex_c7.Thm_GraphBlocks_IsNonseparable_sconn_diff
-- name    : GraphBlocks.IsNonseparable.sconn_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:23:38.779906+00:00
-- url     : https://prove2.me/theorems/cbc78877-a1ed-533c-9a34-4c9216252435
-- title:
--   Is Nonseparable: sconn diff
-- statement:
--   Removing a vertex from a nonseparable set leaves a connected set (unless nothing is left).
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L198-L210
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L198-L210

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

theorem GraphBlocks.IsNonseparable.sconn_diff [Finite V] {S : Set V} (hS : IsNonseparable G S) (x : V)
    (hne : (S \ {x}).Nonempty) : SConn G (S \ {x}) := by sorry
