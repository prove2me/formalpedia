-- Prove2me | Theorems.hex_a2.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_element_eq_of_fst_snd
-- name    : Scott1982.InfoSys.ApproximableMap.element_eq_of_fst_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:44.672046+00:00
-- url     : https://prove2.me/theorems/a297f50a-32e7-5624-8c6d-0a2b12830ed0
-- title:
--   Approximable Map: element eq of fst snd
-- statement:
--   Product elements are determined by their projections (Scott’s uniqueness lemma).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L274-L368
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L274-L368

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

theorem Scott1982.InfoSys.ApproximableMap.element_eq_of_fst_snd (z z' : (productSystem A B).Element)
    (hfst : (fstMap A B).toElement z = (fstMap A B).toElement z')
    (hsnd : (sndMap A B).toElement z = (sndMap A B).toElement z') :
    z = z' := by sorry
