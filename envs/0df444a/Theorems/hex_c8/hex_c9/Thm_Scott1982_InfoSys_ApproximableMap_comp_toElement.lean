-- Prove2me | Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
-- name    : Scott1982.InfoSys.ApproximableMap.comp_toElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:28.092439+00:00
-- url     : https://prove2.me/theorems/c8c96083-29e0-5f51-b665-9da6456ad157
-- title:
--   Approximable Map: comp to Element
-- statement:
--   **Proposition 5.5(ii).** `(g ∘ f)(x) = g(f(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition55.lean#L54-L76
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition55.lean#L54-L76

import Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {A : InfoSys α} {B : InfoSys β} {C : InfoSys γ}

theorem Scott1982.InfoSys.ApproximableMap.comp_toElement (g : ApproximableMap B C) (f : ApproximableMap A B) (x : A.Element) :
    (comp g f).toElement x = g.toElement (f.toElement x) := by sorry
