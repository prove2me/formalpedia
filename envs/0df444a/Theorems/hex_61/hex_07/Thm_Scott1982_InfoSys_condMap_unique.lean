-- Prove2me | Theorems.hex_61.hex_07.Thm_Scott1982_InfoSys_condMap_unique
-- name    : Scott1982.InfoSys.condMap_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:42.779834+00:00
-- url     : https://prove2.me/theorems/61073fd9-7cc0-5808-80b0-40657e5b892a
-- title:
--   Info Sys: cond Map unique
-- statement:
--   Every strict BOOL-map is `cond` of its values at true and false.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L720-L787
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid75.lean#L720-L787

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

theorem Scott1982.InfoSys.condMap_unique (f : ApproximableMap boolSystem A) (hf : IsStrict boolSystem A f) :
    f = condMap A (f.toElement boolTrue) (f.toElement boolFalse) := by sorry
