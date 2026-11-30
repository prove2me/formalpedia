-- Prove2me | Theorems.hex_be.hex_b9.Thm_Scott1982_InfoSys_proposition_2_3_ii
-- name    : Scott1982.InfoSys.proposition_2_3_ii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:00.450002+00:00
-- url     : https://prove2.me/theorems/beb9eab3-dd0f-57c5-8792-ee5b498e2c0b
-- title:
--   Info Sys: proposition 2 3 ii
-- statement:
--   **Proposition 2.3(ii).** `u ⊢ v` implies `u ∪' v ∈ Con`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L82-L98
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L82-L98

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.proposition_2_3_ii {u v : Finset α} (hu : u ∈ sys.Con) (h : sys.EntSet u v) :
    u ∪' v ∈ sys.Con := by sorry
