-- Prove2me | Theorems.hex_70.hex_5c.Thm_Scott1982_Factoid84_not_RogueApprox_idMap
-- name    : Scott1982.Factoid84.not_RogueApprox_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:25:23.169901+00:00
-- url     : https://prove2.me/theorems/705c817b-05b3-5a6c-a8e1-7755a0a949b1
-- title:
--   Factoid84: not Rogue Approx id Map
-- statement:
--   The Factoid84 construction uses the not Rogue Approx id Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid84.lean#L301-L313
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid84.lean#L301-L313

import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_ca.hex_85.Def_Scott1982_Factoid84
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open InfoSys
open ApproximableMap
open Scott1982.Factoid84

theorem Scott1982.Factoid84.not_RogueApprox_idMap : ¬ RogueApprox (idMap P) := by sorry
