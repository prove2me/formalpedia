-- Prove2me | Theorems.hex_86.hex_ef.Thm_Scott1982_InfoSys_botElement_inf
-- name    : Scott1982.InfoSys.botElement_inf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:48.411407+00:00
-- url     : https://prove2.me/theorems/86ef29a1-23ab-5823-9cf6-2e878f2a54bd
-- title:
--   Info Sys: bot Element inf
-- statement:
--   `⊥` is a zero for meet: `⊥ ∩ x = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L85-L86
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L85-L86

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.botElement_inf (x : sys.Element) : sys.inf sys.botElement x = sys.botElement := by sorry
