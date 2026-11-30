-- Prove2me | Theorems.hex_95.hex_cb.Thm_Scott1982_InfoSys_ApproximableMap_approxMap_to_unit_eq_const
-- name    : Scott1982.InfoSys.ApproximableMap.approxMap_to_unit_eq_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:56.278325+00:00
-- url     : https://prove2.me/theorems/95cb7852-732c-56dc-990d-302c290ee6b3
-- title:
--   Approximable Map: approx Map to unit eq const
-- statement:
--   There is a unique approximable map into `1`, namely `const(⊥_1)`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L69-L71
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid65.lean#L69-L71

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α : Type*} [DecidableEq α] {A : InfoSys α}

theorem Scott1982.InfoSys.ApproximableMap.approxMap_to_unit_eq_const (f : ApproximableMap A unitSystem) :
    f = constMap (A := A) unitSystem.botElement := by sorry
