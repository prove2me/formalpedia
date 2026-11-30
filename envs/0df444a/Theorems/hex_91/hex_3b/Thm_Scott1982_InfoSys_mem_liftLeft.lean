-- Prove2me | Theorems.hex_91.hex_3b.Thm_Scott1982_InfoSys_mem_liftLeft
-- name    : Scott1982.InfoSys.mem_liftLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:41.704252+00:00
-- url     : https://prove2.me/theorems/913b6c5e-84e9-5d82-8c6b-4ba79a64b1e6
-- title:
--   Info Sys: mem lift Left
-- statement:
--   The Info Sys construction uses the mem lift Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L93-L96
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L93-L96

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

theorem Scott1982.InfoSys.mem_liftLeft {v : Finset α} {p : ProdToken A B} :
    p ∈ liftLeft A B v ↔ ∃ x ∈ v, p = mkLeft A B x := by sorry
