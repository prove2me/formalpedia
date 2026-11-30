-- Prove2me | Theorems.hex_5a.hex_d2.Thm_Scott1982_InfoSys_lftFinset_funion
-- name    : Scott1982.InfoSys.lftFinset_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:11.417178+00:00
-- url     : https://prove2.me/theorems/5ad2f039-26d7-5ee5-8f43-12fe6b6f2b3a
-- title:
--   Info Sys: lft Finset funion
-- statement:
--   The Info Sys construction uses the lft Finset funion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Sum.lean#L324-L336
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Sum.lean#L324-L336

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.lftFinset_funion (u v : Finset (SumToken α β)) :
    lftFinset (u ∪' v) = lftFinset u ∪' lftFinset v := by sorry
