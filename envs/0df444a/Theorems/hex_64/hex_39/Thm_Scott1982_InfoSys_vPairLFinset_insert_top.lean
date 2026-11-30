-- Prove2me | Theorems.hex_64.hex_39.Thm_Scott1982_InfoSys_vPairLFinset_insert_top
-- name    : Scott1982.InfoSys.vPairLFinset_insert_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:47.299857+00:00
-- url     : https://prove2.me/theorems/6439ddc0-c2de-554a-bc8d-5c00e9c549a6
-- title:
--   Info Sys: v Pair LFinset insert top
-- statement:
--   The Info Sys construction uses the v Pair LFinset insert top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L186-L191
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L186-L191

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.vPairLFinset_insert_top (u : Finset VToken) :
    vPairLFinset (insert (.top : VToken) u) = vPairLFinset u := by sorry
