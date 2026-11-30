-- Prove2me | Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
-- name    : Scott1982.InfoSys.ApproximableMap.mem_toElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:11:55.37446+00:00
-- url     : https://prove2.me/theorems/8db4b69c-79e1-5a6c-a3ac-e20e3abb5a89
-- title:
--   Approximable Map: mem to Element
-- statement:
--   The Approximable Map construction uses the mem to Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Approximable.lean#L131-L133
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Approximable.lean#L131-L133

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
open Scott1982.InfoSys.ApproximableMap
variable {A : InfoSys α} {B : InfoSys β}

theorem Scott1982.InfoSys.ApproximableMap.mem_toElement (f : ApproximableMap A B) (x : A.Element) {Y : β} :
    Y ∈ (f.toElement x).carrier ↔ ∃ u : Finset α, ↑u ⊆ x.carrier ∧ f.rel u {Y} := by sorry
