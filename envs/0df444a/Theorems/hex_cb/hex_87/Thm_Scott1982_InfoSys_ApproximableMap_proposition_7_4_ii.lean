-- Prove2me | Theorems.hex_cb.hex_87.Thm_Scott1982_InfoSys_ApproximableMap_proposition_7_4_ii
-- name    : Scott1982.InfoSys.ApproximableMap.proposition_7_4_ii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:36.698563+00:00
-- url     : https://prove2.me/theorems/cb87fc1e-2f33-5b11-b60a-d8c34d3cb96a
-- title:
--   Approximable Map: proposition 7 4 ii
-- statement:
--   **Proposition 7.4(ii).**
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L35-L37
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L35-L37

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

theorem Scott1982.InfoSys.ApproximableMap.proposition_7_4_ii (f : ApproximableMap A A) :
    f.toElement (fixElement A f) = fixElement A f := by sorry
