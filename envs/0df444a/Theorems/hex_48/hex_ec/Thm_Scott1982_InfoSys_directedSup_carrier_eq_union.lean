-- Prove2me | Theorems.hex_48.hex_ec.Thm_Scott1982_InfoSys_directedSup_carrier_eq_union
-- name    : Scott1982.InfoSys.directedSup_carrier_eq_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:07.607898+00:00
-- url     : https://prove2.me/theorems/48ecaf2e-b483-5de4-aee6-ecbd8d836ae5
-- title:
--   Info Sys: directed Sup carrier eq union
-- statement:
--   For directed families, the lub carrier equals the raw union (already deductively closed).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid44.lean#L88-L96
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid44.lean#L88-L96

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.directedSup_carrier_eq_union (S : Set sys.Element) (hne : S.Nonempty)
    (hdir : sys.IsDirected S) :
    (sys.directedSup S hne hdir).carrier = sys.familyUnionCarrier S := by sorry
