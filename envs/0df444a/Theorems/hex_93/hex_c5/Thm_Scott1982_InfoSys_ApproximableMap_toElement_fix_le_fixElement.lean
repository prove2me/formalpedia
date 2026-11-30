-- Prove2me | Theorems.hex_93.hex_c5.Thm_Scott1982_InfoSys_ApproximableMap_toElement_fix_le_fixElement
-- name    : Scott1982.InfoSys.ApproximableMap.toElement_fix_le_fixElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:36.682929+00:00
-- url     : https://prove2.me/theorems/93c5b528-ec0e-4f98-8dba-b15cfc06e3f0
-- title:
--   Approximable Map: to Element fix le fix Element
-- statement:
--   The Approximable Map construction uses the to Element fix le fix Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L128-L143
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L128-L143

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

theorem Scott1982.InfoSys.ApproximableMap.toElement_fix_le_fixElement (f : ApproximableMap A A) (g : ApproximableMap B B)
    (h : ApproximableMap A B)
    (hcomm : comp h f = comp g h)
    (hstrict : h.toElement A.botElement = B.botElement) :
    h.toElement (fixElement A f) ≤ fixElement B g := by sorry
