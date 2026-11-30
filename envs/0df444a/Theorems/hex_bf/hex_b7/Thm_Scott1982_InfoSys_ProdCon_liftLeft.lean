-- Prove2me | Theorems.hex_bf.hex_b7.Thm_Scott1982_InfoSys_ProdCon_liftLeft
-- name    : Scott1982.InfoSys.ProdCon_liftLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:32.976812+00:00
-- url     : https://prove2.me/theorems/bfb7f6e4-269c-4184-8b21-fbb21acad4dd
-- title:
--   Info Sys: Prod Con lift Left
-- statement:
--   The Info Sys construction uses the Prod Con lift Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L146-L151
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L146-L151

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

theorem Scott1982.InfoSys.ProdCon_liftLeft {v : Finset α} (hv : v ∈ A.Con) :
    ProdCon A B (liftLeft A B v) := by sorry
