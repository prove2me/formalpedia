-- Prove2me | Theorems.hex_9a.hex_f4.Thm_Scott1982_InfoSys_inf_le_iff
-- name    : Scott1982.InfoSys.inf_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:57.777785+00:00
-- url     : https://prove2.me/theorems/9af4de1b-218e-54cd-93db-8fd263b8f64c
-- title:
--   Info Sys: inf le iff
-- statement:
--   Meet is the greatest lower bound.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L44-L46
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L44-L46

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.inf_le_iff {x y z : sys.Element} : z ≤ sys.inf x y ↔ z ≤ x ∧ z ≤ y := by sorry
