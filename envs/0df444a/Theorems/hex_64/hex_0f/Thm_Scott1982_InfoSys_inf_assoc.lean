-- Prove2me | Theorems.hex_64.hex_0f.Thm_Scott1982_InfoSys_inf_assoc
-- name    : Scott1982.InfoSys.inf_assoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:08.708739+00:00
-- url     : https://prove2.me/theorems/640f4839-430a-4ec3-902e-3fc099c9f762
-- title:
--   Info Sys: inf assoc
-- statement:
--   The Info Sys construction uses the inf assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L69-L78
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L69-L78

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.inf_assoc (x y z : sys.Element) : sys.inf (sys.inf x y) z = sys.inf x (sys.inf y z) := by sorry
