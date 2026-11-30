-- Prove2me | Theorems.hex_c7.hex_c9.Thm_Scott1982_InfoSys_VCon_any
-- name    : Scott1982.InfoSys.VCon_any
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:54.214171+00:00
-- url     : https://prove2.me/theorems/c7c9e8c2-eb4e-48d9-bf91-8b302326618a
-- title:
--   Info Sys: VCon any
-- statement:
--   The Info Sys construction uses the VCon any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L233-L233
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L233-L233

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.VCon_any (u : Finset VToken) : VCon u := by sorry
