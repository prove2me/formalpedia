-- Prove2me | Theorems.hex_75.hex_48.Thm_Scott1982_InfoSys_directedSup_le
-- name    : Scott1982.InfoSys.directedSup_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:22.861996+00:00
-- url     : https://prove2.me/theorems/75489b07-faa9-42ce-841d-66379718a209
-- title:
--   Info Sys: directed Sup le
-- statement:
--   The Info Sys construction uses the directed Sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid44.lean#L83-L85
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid44.lean#L83-L85

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.directedSup_le (S : Set sys.Element) (hne : S.Nonempty) (hdir : sys.IsDirected S)
    {z : sys.Element} (h : ∀ x ∈ S, x ≤ z) : sys.directedSup S hne hdir ≤ z := by sorry
