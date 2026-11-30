-- Prove2me | Theorems.hex_c9.hex_7b.Thm_Scott1982_InfoSys_sndFinset_funion
-- name    : Scott1982.InfoSys.sndFinset_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:09.309327+00:00
-- url     : https://prove2.me/theorems/c97b21db-0ca3-4cbd-85a1-a10def263dca
-- title:
--   Info Sys: snd Finset funion
-- statement:
--   The Info Sys construction uses the snd Finset funion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Product.lean#L247-L261
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Product.lean#L247-L261

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.sndFinset_funion (u v : Finset (ProdToken A B)) :
    sndFinset A B (u ∪' v) = sndFinset A B u ∪' sndFinset A B v := by sorry
