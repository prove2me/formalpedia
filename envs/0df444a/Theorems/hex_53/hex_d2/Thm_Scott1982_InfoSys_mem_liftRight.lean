-- Prove2me | Theorems.hex_53.hex_d2.Thm_Scott1982_InfoSys_mem_liftRight
-- name    : Scott1982.InfoSys.mem_liftRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:47.510105+00:00
-- url     : https://prove2.me/theorems/53d228f0-5585-554f-8eb7-6733fa7f7024
-- title:
--   Info Sys: mem lift Right
-- statement:
--   The Info Sys construction uses the mem lift Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L98-L101
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L98-L101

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

theorem Scott1982.InfoSys.mem_liftRight {w : Finset β} {p : ProdToken A B} :
    p ∈ liftRight A B w ↔ ∃ y ∈ w, p = mkRight A B y := by sorry
