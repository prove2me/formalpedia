-- Prove2me | Theorems.hex_c9.hex_b9.Thm_Scott1982_InfoSys_le_iff_inf_eq
-- name    : Scott1982.InfoSys.le_iff_inf_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:00.303774+00:00
-- url     : https://prove2.me/theorems/c9b98a7b-cfa8-5617-a18e-c029046facce
-- title:
--   Info Sys: le iff inf eq
-- statement:
--   **Factoid 4.1.** `x ⊆ y` iff `x ∩ y = x`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L49-L59
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L49-L59

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.le_iff_inf_eq {x y : sys.Element} : x ≤ y ↔ sys.inf x y = x := by sorry
