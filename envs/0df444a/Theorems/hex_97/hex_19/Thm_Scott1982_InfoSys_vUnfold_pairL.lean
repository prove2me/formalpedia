-- Prove2me | Theorems.hex_97.hex_19.Thm_Scott1982_InfoSys_vUnfold_pairL
-- name    : Scott1982.InfoSys.vUnfold_pairL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:11:05.469073+00:00
-- url     : https://prove2.me/theorems/9719adb4-79cc-431d-a278-505e0a962732
-- title:
--   Info Sys: v Unfold pair L
-- statement:
--   The Info Sys construction uses the v Unfold pair L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L375-L376
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L375-L376

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.vUnfold_pairL (x : VToken) :
    vUnfold (.pairL x) = ⟨(x, .bot), Or.inr rfl⟩ := by sorry
