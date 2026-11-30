-- Prove2me | Theorems.hex_5e.hex_36.Thm_Scott1982_InfoSys_inf_botElement
-- name    : Scott1982.InfoSys.inf_botElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:04.813052+00:00
-- url     : https://prove2.me/theorems/5e36f358-185c-5c4f-9fea-9f10904146bc
-- title:
--   Info Sys: inf bot Element
-- statement:
--   The Info Sys construction uses the inf bot Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L88-L89
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L88-L89

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.inf_botElement (x : sys.Element) : sys.inf x sys.botElement = sys.botElement := by sorry
