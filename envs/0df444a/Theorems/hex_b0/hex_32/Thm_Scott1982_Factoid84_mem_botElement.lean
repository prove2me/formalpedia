-- Prove2me | Theorems.hex_b0.hex_32.Thm_Scott1982_Factoid84_mem_botElement
-- name    : Scott1982.Factoid84.mem_botElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:53.004273+00:00
-- url     : https://prove2.me/theorems/b0322902-22e7-51c4-bdc0-b9d35412e641
-- title:
--   Factoid84: mem bot Element
-- statement:
--   The Factoid84 construction uses the mem bot Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid84.lean#L87-L95
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid84.lean#L87-L95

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

theorem Scott1982.Factoid84.mem_botElement (x : ℕ) : x ∈ botElement.carrier ↔ x = 0 := by sorry
