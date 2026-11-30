-- Prove2me | Theorems.hex_d6.hex_ba.Thm_Scott1982_InfoSys_closures_directed
-- name    : Scott1982.InfoSys.closures_directed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:43.544293+00:00
-- url     : https://prove2.me/theorems/d6bac727-0a35-5476-9e43-b2804a00fcd9
-- title:
--   Info Sys: closures directed
-- statement:
--   The family of finite approximations to `x` is directed under `≤`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L70-L86
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L70-L86

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.closures_directed (x : sys.Element) {u v : Finset α}
    (hu : u ∈ sys.Con) (hv : v ∈ sys.Con)
    (huX : ↑u ⊆ x.carrier) (hvX : ↑v ⊆ x.carrier) :
    ∃ (w : Finset α) (hw : w ∈ sys.Con),
      ↑w ⊆ x.carrier ∧
        sys.closure u hu ≤ sys.closure w hw ∧
        sys.closure v hv ≤ sys.closure w hw := by sorry
