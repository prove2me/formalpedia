-- Prove2me | Theorems.hex_b6.hex_c2.Thm_Scott1982_InfoSys_closure_le_of_entSet
-- name    : Scott1982.InfoSys.closure_le_of_entSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:58.638132+00:00
-- url     : https://prove2.me/theorems/b6c2fc60-78fa-5bd6-af70-9150df4fe659
-- title:
--   Info Sys: closure le of ent Set
-- statement:
--   If `w` entails every member of `u`, then `ū ⊆ w̄`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L28-L31
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L28-L31

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.closure_le_of_entSet {u w : Finset α} (hu : u ∈ sys.Con) (hw : w ∈ sys.Con)
    (h : sys.EntSet w u) : sys.closure u hu ≤ sys.closure w hw := by sorry
