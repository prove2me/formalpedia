-- Prove2me | Theorems.hex_4a.hex_57.Thm_Scott1982_InfoSys_ApproximableMap_toElement_mono
-- name    : Scott1982.InfoSys.ApproximableMap.toElement_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:11.752861+00:00
-- url     : https://prove2.me/theorems/4a5719df-5a5f-5183-a9d2-719c36a01f14
-- title:
--   Approximable Map: to Element mono
-- statement:
--   The Approximable Map construction uses the to Element mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Approximable.lean#L135-L138
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Approximable.lean#L135-L138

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

theorem Scott1982.InfoSys.ApproximableMap.toElement_mono (f : ApproximableMap A B) {x y : A.Element} (hxy : x ≤ y) :
    f.toElement x ≤ f.toElement y := by sorry
