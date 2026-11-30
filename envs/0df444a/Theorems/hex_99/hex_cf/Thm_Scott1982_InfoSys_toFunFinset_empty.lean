-- Prove2me | Theorems.hex_99.hex_cf.Thm_Scott1982_InfoSys_toFunFinset_empty
-- name    : Scott1982.InfoSys.toFunFinset_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:36.1986+00:00
-- url     : https://prove2.me/theorems/99cfcf51-ab08-5ffd-a1e9-d48aa922dda6
-- title:
--   Info Sys: to Fun Finset empty
-- statement:
--   The Info Sys construction uses the to Fun Finset empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L233-L241
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L233-L241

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

theorem Scott1982.InfoSys.toFunFinset_empty :
    toFunFinset A B (∅ : Finset (StrictFunToken A B)) = (∅ : Finset (FunToken A B)) := by sorry
