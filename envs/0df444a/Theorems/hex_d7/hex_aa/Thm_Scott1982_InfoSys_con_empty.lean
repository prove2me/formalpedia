-- Prove2me | Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
-- name    : Scott1982.InfoSys.con_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:18.719699+00:00
-- url     : https://prove2.me/theorems/d7aa0b5f-7334-4376-b07a-22025876cf15
-- title:
--   Info Sys: con empty
-- statement:
--   Empty set is consistent (subset of any singleton).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/InfoSys.lean#L124-L125
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/InfoSys.lean#L124-L125

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
set_option autoImplicit true
open Scott1982
universe u
open Scott1982.InfoSys
variable {α : Type u} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.con_empty : (∅ : Finset α) ∈ sys.Con := by sorry
