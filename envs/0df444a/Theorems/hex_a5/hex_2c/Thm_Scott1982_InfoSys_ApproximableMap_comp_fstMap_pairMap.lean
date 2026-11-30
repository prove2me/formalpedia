-- Prove2me | Theorems.hex_a5.hex_2c.Thm_Scott1982_InfoSys_ApproximableMap_comp_fstMap_pairMap
-- name    : Scott1982.InfoSys.ApproximableMap.comp_fstMap_pairMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:03.723197+00:00
-- url     : https://prove2.me/theorems/a52c83b8-d3ea-4184-a46b-37d3301fb6c8
-- title:
--   Approximable Map: comp fst Map pair Map
-- statement:
--   `fst ∘ ⟨f, g⟩ = f`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L371-L388
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L371-L388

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

theorem Scott1982.InfoSys.ApproximableMap.comp_fstMap_pairMap (f : ApproximableMap C A) (g : ApproximableMap C B) :
    comp (fstMap A B) (pairMap A B f g) = f := by sorry
