-- Prove2me | Theorems.hex_b3.hex_77.Thm_Scott1982_InfoSys_ApproximableMap_toElement_fixElement_le
-- name    : Scott1982.InfoSys.ApproximableMap.toElement_fixElement_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:28.182138+00:00
-- url     : https://prove2.me/theorems/b37743c7-a3f7-5503-8b9b-04881dcaade7
-- title:
--   Approximable Map: to Element fix Element le
-- statement:
--   **Theorem 7.3(ii).** `f(fix(f)) ⊆ fix(f)`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L293-L307
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L293-L307

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap

theorem Scott1982.InfoSys.ApproximableMap.toElement_fixElement_le (f : ApproximableMap A A) :
    f.toElement (fixElement A f) ≤ fixElement A f := by sorry
