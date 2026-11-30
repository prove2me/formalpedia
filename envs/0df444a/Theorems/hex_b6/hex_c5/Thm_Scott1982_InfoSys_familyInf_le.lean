-- Prove2me | Theorems.hex_b6.hex_c5.Thm_Scott1982_InfoSys_familyInf_le
-- name    : Scott1982.InfoSys.familyInf_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:05.411716+00:00
-- url     : https://prove2.me/theorems/b6c5bc1f-5d33-53a0-9a89-9c04c768ea27
-- title:
--   Info Sys: family Inf le
-- statement:
--   The Info Sys construction uses the family Inf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L41-L43
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid42.lean#L41-L43

import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.familyInf_le (S : Set sys.Element) (hne : S.Nonempty) {x : sys.Element}
    (hx : x ∈ S) : sys.familyInf S hne ≤ x := by sorry
