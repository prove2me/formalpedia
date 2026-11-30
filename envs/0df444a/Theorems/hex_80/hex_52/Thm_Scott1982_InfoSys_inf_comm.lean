-- Prove2me | Theorems.hex_80.hex_52.Thm_Scott1982_InfoSys_inf_comm
-- name    : Scott1982.InfoSys.inf_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:49.085773+00:00
-- url     : https://prove2.me/theorems/8052dbe6-012f-4a9d-92f9-3d0e2d9c2b7b
-- title:
--   Info Sys: inf comm
-- statement:
--   The Info Sys construction uses the inf comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L64-L67
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L64-L67

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.inf_comm (x y : sys.Element) : sys.inf x y = sys.inf y x := by sorry
