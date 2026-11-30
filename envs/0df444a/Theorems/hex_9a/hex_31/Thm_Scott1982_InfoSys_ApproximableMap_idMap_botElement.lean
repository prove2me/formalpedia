-- Prove2me | Theorems.hex_9a.hex_31.Thm_Scott1982_InfoSys_ApproximableMap_idMap_botElement
-- name    : Scott1982.InfoSys.ApproximableMap.idMap_botElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:32.056616+00:00
-- url     : https://prove2.me/theorems/9a31c258-cfd4-57c1-ab24-e62bea828f48
-- title:
--   Approximable Map: id Map bot Element
-- statement:
--   Identity is strict, so 7.4(iii) specializes to a tautology on `fix` itself.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L164-L165
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L164-L165

import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_39.hex_0d.Def_Scott1982_Proposition74
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.ApproximableMap.idMap_botElement : (idMap A).toElement A.botElement = A.botElement := by sorry
