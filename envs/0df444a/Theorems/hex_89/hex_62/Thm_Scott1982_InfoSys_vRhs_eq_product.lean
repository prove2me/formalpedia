-- Prove2me | Theorems.hex_89.hex_62.Thm_Scott1982_InfoSys_vRhs_eq_product
-- name    : Scott1982.InfoSys.vRhs_eq_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:54.621046+00:00
-- url     : https://prove2.me/theorems/89623b6c-a0c3-51d2-80f6-0bbb45f7148f
-- title:
--   Info Sys: v Rhs eq product
-- statement:
--   The Info Sys construction uses the v Rhs eq product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L385-L385
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L385-L385

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.vRhs_eq_product : vRhs = productSystem vSystem vSystem := by sorry
