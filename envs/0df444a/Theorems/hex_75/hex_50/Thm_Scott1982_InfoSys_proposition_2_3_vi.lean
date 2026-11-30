-- Prove2me | Theorems.hex_75.hex_50.Thm_Scott1982_InfoSys_proposition_2_3_vi
-- name    : Scott1982.InfoSys.proposition_2_3_vi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:01.633138+00:00
-- url     : https://prove2.me/theorems/7550d45c-9a55-568b-b808-a0122c376549
-- title:
--   Info Sys: proposition 2 3 vi
-- statement:
--   **Proposition 2.3(vi).** `u ⊢ v` and `u ⊢ v'` imply `u ⊢ v ∪' v'`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L74-L79
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L74-L79

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.proposition_2_3_vi {u v v' : Finset α}
    (huv : sys.EntSet u v) (huv' : sys.EntSet u v') : sys.EntSet u (v ∪' v') := by sorry
