-- Prove2me | Theorems.hex_54.hex_2e.Thm_Scott1982_InfoSys_ApproximableMap_entSet_liftLft_of_left_only
-- name    : Scott1982.InfoSys.ApproximableMap.entSet_liftLft_of_left_only
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:35.328725+00:00
-- url     : https://prove2.me/theorems/542e46fa-07d1-59c8-a2f0-3b5aa8f1dc6d
-- title:
--   Approximable Map: ent Set lift Lft of left only
-- statement:
--   The Approximable Map construction uses the ent Set lift Lft of left only property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L648-L665
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L648-L665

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

theorem Scott1982.InfoSys.ApproximableMap.entSet_liftLft_of_left_only {u : Finset (SumToken α β)}
    (hu : SumCon A B u) (hr : rhtFinset u = ∅) :
    (sumSystem A B).EntSet (liftSumLeft (β := β) (lftFinset u)) u := by sorry
