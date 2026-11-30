-- Prove2me | Theorems.hex_5a.hex_07.Thm_Scott1982_InfoSys_le_directedSup
-- name    : Scott1982.InfoSys.le_directedSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:13.075367+00:00
-- url     : https://prove2.me/theorems/5a0707d6-283f-5786-ac6e-0cf5b4cd9052
-- title:
--   Info Sys: le directed Sup
-- statement:
--   The Info Sys construction uses the le directed Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid44.lean#L79-L81
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid44.lean#L79-L81

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.le_directedSup (S : Set sys.Element) (hne : S.Nonempty) (hdir : sys.IsDirected S)
    {x : sys.Element} (hx : x ∈ S) : x ≤ sys.directedSup S hne hdir := by sorry
