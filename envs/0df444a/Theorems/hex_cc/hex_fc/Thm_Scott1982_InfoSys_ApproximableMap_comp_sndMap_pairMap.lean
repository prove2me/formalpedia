-- Prove2me | Theorems.hex_cc.hex_fc.Thm_Scott1982_InfoSys_ApproximableMap_comp_sndMap_pairMap
-- name    : Scott1982.InfoSys.ApproximableMap.comp_sndMap_pairMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:13.641537+00:00
-- url     : https://prove2.me/theorems/ccfc4565-1e28-47c7-908c-648e5d2bd918
-- title:
--   Approximable Map: comp snd Map pair Map
-- statement:
--   `snd ∘ ⟨f, g⟩ = g`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L391-L408
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L391-L408

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}

theorem Scott1982.InfoSys.ApproximableMap.comp_sndMap_pairMap (f : ApproximableMap C A) (g : ApproximableMap C B) :
    comp (sndMap A B) (pairMap A B f g) = g := by sorry
