-- Prove2me | Theorems.hex_c6.hex_fd.Thm_Scott1982_InfoSys_exists_unique_total_of_allConsistent
-- name    : Scott1982.InfoSys.exists_unique_total_of_allConsistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:20.224698+00:00
-- url     : https://prove2.me/theorems/c6fdc1a2-9914-5bb1-9f9b-9fa21628fcad
-- title:
--   Info Sys: exists unique total of all Consistent
-- statement:
--   The Info Sys construction uses the exists unique total of all Consistent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L52-L55
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L52-L55

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.exists_unique_total_of_allConsistent (h : sys.AllConsistent) :
    ∃! x : sys.Element, sys.IsTotal x := by sorry
