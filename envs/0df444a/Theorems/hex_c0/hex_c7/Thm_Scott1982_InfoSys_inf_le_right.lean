-- Prove2me | Theorems.hex_c0.hex_c7.Thm_Scott1982_InfoSys_inf_le_right
-- name    : Scott1982.InfoSys.inf_le_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:13.030036+00:00
-- url     : https://prove2.me/theorems/c0c70d09-255d-5525-8aef-53c9395bf540
-- title:
--   Info Sys: inf le right
-- statement:
--   The Info Sys construction uses the inf le right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L37-L38
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L37-L38

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.inf_le_right (x y : sys.Element) : sys.inf x y ≤ y := by sorry
