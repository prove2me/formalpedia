-- Prove2me | Theorems.hex_80.hex_fb.Thm_Scott1982_InfoSys_entSet_singleton_tru_of_ent_tru
-- name    : Scott1982.InfoSys.entSet_singleton_tru_of_ent_tru
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:32.418313+00:00
-- url     : https://prove2.me/theorems/80fb9a68-e7f3-57f0-9325-ddd17fc4b062
-- title:
--   Info Sys: ent Set singleton tru of ent tru
-- statement:
--   The Info Sys construction uses the ent Set singleton tru of ent tru property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L675-L695
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L675-L695

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open ApproximableMap

theorem Scott1982.InfoSys.entSet_singleton_tru_of_ent_tru {u : Finset BoolToken}
    (_hu : u ∈ boolSystem.Con) (h : boolSystem.Ent u .tru) :
    boolSystem.EntSet ({BoolToken.tru} : Finset BoolToken) u := by sorry
