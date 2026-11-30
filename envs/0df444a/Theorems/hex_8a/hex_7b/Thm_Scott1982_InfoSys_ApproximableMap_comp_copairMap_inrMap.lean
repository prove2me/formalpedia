-- Prove2me | Theorems.hex_8a.hex_7b.Thm_Scott1982_InfoSys_ApproximableMap_comp_copairMap_inrMap
-- name    : Scott1982.InfoSys.ApproximableMap.comp_copairMap_inrMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:42.206506+00:00
-- url     : https://prove2.me/theorems/8a7bf976-3a8e-5235-a8f1-b292d5c5cfec
-- title:
--   Approximable Map: comp copair Map inr Map
-- statement:
--   The Approximable Map construction uses the comp copair Map inr Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L340-L366
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L340-L366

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

theorem Scott1982.InfoSys.ApproximableMap.comp_copairMap_inrMap (f : ApproximableMap A C) (g : ApproximableMap B C) :
    comp (copairMap A B f g) (inrMap A B) = g := by sorry
