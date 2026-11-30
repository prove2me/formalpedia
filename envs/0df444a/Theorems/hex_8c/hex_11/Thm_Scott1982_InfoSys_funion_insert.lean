-- Prove2me | Theorems.hex_8c.hex_11.Thm_Scott1982_InfoSys_funion_insert
-- name    : Scott1982.InfoSys.funion_insert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:10.414722+00:00
-- url     : https://prove2.me/theorems/8c11ab71-1401-5f48-b88f-119dc815f94a
-- title:
--   Info Sys: funion insert
-- statement:
--   `u ∪' insert a t = insert a (u ∪' t)`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L28-L43
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L28-L43

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.funion_insert (u : Finset α) (a : α) (t : Finset α) :
    u ∪' insert a t = insert a (u ∪' t) := by sorry
