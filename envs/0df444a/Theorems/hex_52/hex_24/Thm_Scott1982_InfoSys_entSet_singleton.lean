-- Prove2me | Theorems.hex_52.hex_24.Thm_Scott1982_InfoSys_entSet_singleton
-- name    : Scott1982.InfoSys.entSet_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:44.12124+00:00
-- url     : https://prove2.me/theorems/52243e5d-864f-51e5-9fb7-aa06f098a8d7
-- title:
--   Info Sys: ent Set singleton
-- statement:
--   The Info Sys construction uses the ent Set singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Definition22.lean#L33-L41
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Definition22.lean#L33-L41

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
universe u
variable {α : Type u} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.entSet_singleton {u : Finset α} {X : α} :
    sys.EntSet u {X} ↔ sys.Ent u X := by sorry
