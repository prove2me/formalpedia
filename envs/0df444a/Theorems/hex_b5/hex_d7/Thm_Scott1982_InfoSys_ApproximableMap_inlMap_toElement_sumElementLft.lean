-- Prove2me | Theorems.hex_b5.hex_d7.Thm_Scott1982_InfoSys_ApproximableMap_inlMap_toElement_sumElementLft
-- name    : Scott1982.InfoSys.ApproximableMap.inlMap_toElement_sumElementLft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:48.644357+00:00
-- url     : https://prove2.me/theorems/b5d723f6-46f1-5295-af2a-9528d84ff2ac
-- title:
--   Approximable Map: inl Map to Element sum Element Lft
-- statement:
--   The Approximable Map construction uses the inl Map to Element sum Element Lft property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L526-L563
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L526-L563

import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_c5.hex_6d.Def_Scott1982_Proposition64
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
set_option linter.unusedSectionVars false
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}

theorem Scott1982.InfoSys.ApproximableMap.inlMap_toElement_sumElementLft (z : (sumSystem A B).Element)
    (x0 : α) (hx0 : SumToken.left x0 ∈ z.carrier) :
    (inlMap A B).toElement (sumElementLft A B z x0 hx0) = z := by sorry
