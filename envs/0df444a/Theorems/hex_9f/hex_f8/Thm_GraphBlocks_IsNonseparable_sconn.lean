-- Prove2me | Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
-- name    : GraphBlocks.IsNonseparable.sconn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:24:02.672548+00:00
-- url     : https://prove2.me/theorems/9ff859c6-aa59-40ef-8b9f-257eaf2699c3
-- title:
--   Is Nonseparable: sconn
-- statement:
--   The Is Nonseparable construction uses the sconn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L194-L195
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L194-L195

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

theorem GraphBlocks.IsNonseparable.sconn {S : Set V} (hS : IsNonseparable G S) : SConn G S := by sorry
