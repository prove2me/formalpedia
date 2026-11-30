-- Prove2me | Theorems.hex_d7.hex_04.Thm_Scott1982_InfoSys_constOp_toElement
-- name    : Scott1982.InfoSys.constOp_toElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:23:20.553222+00:00
-- url     : https://prove2.me/theorems/d70403c9-08e0-5d5d-88b0-2d1ecee89c1d
-- title:
--   Info Sys: const Op to Element
-- statement:
--   The Info Sys construction uses the const Op to Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L70-L84
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L70-L84

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)

theorem Scott1982.InfoSys.constOp_toElement (b : B.Element) :
    (constOp A B).toElement b =
      approxMap_toElement A B (constMap (A := A) b) := by sorry
