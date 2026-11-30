-- Prove2me | Theorems.hex_9d.hex_3c.Thm_Scott1982_InfoSys_ApproximableMap_fixElement_fixed
-- name    : Scott1982.InfoSys.ApproximableMap.fixElement_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:28.762858+00:00
-- url     : https://prove2.me/theorems/9d3cd657-d3b5-40fb-b24e-80d1a6dd0f8f
-- title:
--   Approximable Map: fix Element fixed
-- statement:
--   **Theorem 7.3.** `fix(f)` is a fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L310-L317
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L310-L317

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

theorem Scott1982.InfoSys.ApproximableMap.fixElement_fixed (f : ApproximableMap A A) :
    f.toElement (fixElement A f) = fixElement A f := by sorry
