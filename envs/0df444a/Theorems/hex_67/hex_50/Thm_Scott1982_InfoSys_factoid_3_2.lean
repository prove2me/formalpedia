-- Prove2me | Theorems.hex_67.hex_50.Thm_Scott1982_InfoSys_factoid_3_2
-- name    : Scott1982.InfoSys.factoid_3_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:21.18527+00:00
-- url     : https://prove2.me/theorems/67502510-f1f3-4ab3-8e13-e349b91668ad
-- title:
--   Info Sys: factoid 3 2
-- statement:
--   **Factoid 3.2.** Every element contains `Δ`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid32.lean#L24-L29
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid32.lean#L24-L29

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.factoid_3_2 (x : sys.Element) : sys.bot ∈ x.carrier := by sorry
