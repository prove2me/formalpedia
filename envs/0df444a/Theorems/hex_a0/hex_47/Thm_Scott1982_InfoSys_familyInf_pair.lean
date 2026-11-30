-- Prove2me | Theorems.hex_a0.hex_47.Thm_Scott1982_InfoSys_familyInf_pair
-- name    : Scott1982.InfoSys.familyInf_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:12.705108+00:00
-- url     : https://prove2.me/theorems/a0470eb1-28a7-5454-a491-75640431e3cc
-- title:
--   Info Sys: family Inf pair
-- statement:
--   Binary meet agrees with the two-element family meet.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L55-L67
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L55-L67

import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.familyInf_pair (x y : sys.Element) :
    sys.familyInf ({x, y} : Set sys.Element) ⟨x, Set.mem_insert x {y}⟩ = sys.inf x y := by sorry
