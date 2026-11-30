-- Prove2me | Theorems.hex_ae.hex_4c.Thm_Scott1982_InfoSys_ApproximableMap_entSet_liftRht_of_right_only
-- name    : Scott1982.InfoSys.ApproximableMap.entSet_liftRht_of_right_only
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:00.440895+00:00
-- url     : https://prove2.me/theorems/ae4c97c0-22fe-4b80-a90e-1fc904e0b9aa
-- title:
--   Approximable Map: ent Set lift Rht of right only
-- statement:
--   The Approximable Map construction uses the ent Set lift Rht of right only property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L667-L684
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L667-L684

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

theorem Scott1982.InfoSys.ApproximableMap.entSet_liftRht_of_right_only {u : Finset (SumToken α β)}
    (hu : SumCon A B u) (hl : lftFinset u = ∅) :
    (sumSystem A B).EntSet (liftSumRight (α := α) (rhtFinset u)) u := by sorry
