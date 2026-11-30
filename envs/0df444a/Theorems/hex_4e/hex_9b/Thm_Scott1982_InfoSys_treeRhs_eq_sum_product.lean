-- Prove2me | Theorems.hex_4e.hex_9b.Thm_Scott1982_InfoSys_treeRhs_eq_sum_product
-- name    : Scott1982.InfoSys.treeRhs_eq_sum_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:42.833588+00:00
-- url     : https://prove2.me/theorems/4e9b7353-b277-5273-807c-fdbca1b844c9
-- title:
--   Info Sys: tree Rhs eq sum product
-- statement:
--   The Info Sys construction uses the tree Rhs eq sum product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid81.lean#L666-L668
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid81.lean#L666-L668

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_1a.hex_f0.Def_Scott1982_Factoid81
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.treeRhs_eq_sum_product :
    treeRhs A = sumSystem A (productSystem (treeSystem A) (treeSystem A)) := by sorry
