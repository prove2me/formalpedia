-- Prove2me | Theorems.hex_9f.hex_ed.Thm_Scott1982_InfoSys_element_eq_approxUnion
-- name    : Scott1982.InfoSys.element_eq_approxUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:56.680809+00:00
-- url     : https://prove2.me/theorems/9fed08be-32d8-546f-b9f9-9273460afac1
-- title:
--   Info Sys: element eq approx Union
-- statement:
--   **Factoid 3.6.** Carrier form: `x = ⋃{ū | u ∈ Con, u ⊆ x}`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L65-L67
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L65-L67

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.element_eq_approxUnion (x : sys.Element) : x.carrier = sys.approxUnion x := by sorry
