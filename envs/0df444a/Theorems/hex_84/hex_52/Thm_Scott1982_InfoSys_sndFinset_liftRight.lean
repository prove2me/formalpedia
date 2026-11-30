-- Prove2me | Theorems.hex_84.hex_52.Thm_Scott1982_InfoSys_sndFinset_liftRight
-- name    : Scott1982.InfoSys.sndFinset_liftRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:00.096608+00:00
-- url     : https://prove2.me/theorems/845235ec-14e5-5510-a211-c20ead65ff35
-- title:
--   Info Sys: snd Finset lift Right
-- statement:
--   The Info Sys construction uses the snd Finset lift Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L115-L125
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L115-L125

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

theorem Scott1982.InfoSys.sndFinset_liftRight (w : Finset β) : sndFinset A B (liftRight A B w) = w := by sorry
