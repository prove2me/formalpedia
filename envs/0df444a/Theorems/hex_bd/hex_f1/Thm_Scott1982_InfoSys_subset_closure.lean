-- Prove2me | Theorems.hex_bd.hex_f1.Thm_Scott1982_InfoSys_subset_closure
-- name    : Scott1982.InfoSys.subset_closure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:11:39.353712+00:00
-- url     : https://prove2.me/theorems/bdf139c0-37e5-5366-b386-944cef7bd72c
-- title:
--   Info Sys: subset closure
-- statement:
--   `u ⊆ ū`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid35.lean#L43-L45
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid35.lean#L43-L45

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.subset_closure {u : Finset α} (hu : u ∈ sys.Con) :
    ↑u ⊆ (sys.closure u hu).carrier := by sorry
