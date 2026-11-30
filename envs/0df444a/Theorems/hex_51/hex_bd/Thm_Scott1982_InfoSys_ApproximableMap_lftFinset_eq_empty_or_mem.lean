-- Prove2me | Theorems.hex_51.hex_bd.Thm_Scott1982_InfoSys_ApproximableMap_lftFinset_eq_empty_or_mem
-- name    : Scott1982.InfoSys.ApproximableMap.lftFinset_eq_empty_or_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:35.202943+00:00
-- url     : https://prove2.me/theorems/51bde9dc-e46f-5a8f-91ed-6b64005084a7
-- title:
--   Approximable Map: lft Finset eq empty or mem
-- statement:
--   Choice-free emptiness dichotomy for `lftFinset` (avoids `Finset.decidableEq`).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L619-L631
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L619-L631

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

theorem Scott1982.InfoSys.ApproximableMap.lftFinset_eq_empty_or_mem (u : Finset (SumToken α β)) :
    lftFinset u = ∅ ∨ ∃ x, x ∈ lftFinset u := by sorry
