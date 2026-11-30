-- Prove2me | Theorems.hex_d1.hex_61.Thm_Scott1982_InfoSys_exists_isLUB_iff
-- name    : Scott1982.InfoSys.exists_isLUB_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:17.676153+00:00
-- url     : https://prove2.me/theorems/d161ea76-6ecc-5053-9015-cc363e9edb28
-- title:
--   Info Sys: exists is LUB iff
-- statement:
--   Join exists iff the union is finitely consistent.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L134-L142
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L134-L142

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.exists_isLUB_iff (S : Set sys.Element) :
    (∃ z : sys.Element, (∀ x ∈ S, x ≤ z) ∧ ∀ w, (∀ x ∈ S, x ≤ w) → z ≤ w) ↔
      Nonempty (sys.IsFinitelyConsistent (sys.familyUnionCarrier S)) := by sorry
