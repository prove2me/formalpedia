-- Prove2me | Theorems.hex_73.hex_fd.Thm_Scott1982_InfoSys_fstMap_pairElements
-- name    : Scott1982.InfoSys.fstMap_pairElements
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:24.895422+00:00
-- url     : https://prove2.me/theorems/73fd202a-9767-4e4a-a134-fda56e539dd1
-- title:
--   Info Sys: fst Map pair Elements
-- statement:
--   The Info Sys construction uses the fst Map pair Elements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L585-L603
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L585-L603

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
open ApproximableMap

theorem Scott1982.InfoSys.fstMap_pairElements (x : A.Element) (y : B.Element) :
    (fstMap A B).toElement (pairElements A B x y) = x := by sorry
