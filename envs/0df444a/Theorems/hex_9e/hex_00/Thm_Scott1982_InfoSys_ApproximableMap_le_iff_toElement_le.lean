-- Prove2me | Theorems.hex_9e.hex_00.Thm_Scott1982_InfoSys_ApproximableMap_le_iff_toElement_le
-- name    : Scott1982.InfoSys.ApproximableMap.le_iff_toElement_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:16.610572+00:00
-- url     : https://prove2.me/theorems/9e00fab0-b277-5834-a97e-8dde8539b039
-- title:
--   Approximable Map: le iff to Element le
-- statement:
--   **Proposition 5.3(iii).** `f ⊆ g` iff `f(x) ⊆ g(x)` for all elements `x`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L102-L114
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L102-L114

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : InfoSys α} {B : InfoSys β}

theorem Scott1982.InfoSys.ApproximableMap.le_iff_toElement_le (f g : ApproximableMap A B) :
    Le f g ↔ ∀ x : A.Element, f.toElement x ≤ g.toElement x := by sorry
