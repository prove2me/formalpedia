-- Prove2me | Theorems.hex_4f.hex_98.Thm_Scott1982_InfoSys_liftLeft_funion
-- name    : Scott1982.InfoSys.liftLeft_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:52.350365+00:00
-- url     : https://prove2.me/theorems/4f98c671-8e98-5159-83af-856965583022
-- title:
--   Info Sys: lift Left funion
-- statement:
--   The Info Sys construction uses the lift Left funion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L362-L376
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L362-L376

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

theorem Scott1982.InfoSys.liftLeft_funion (u u' : Finset α) :
    liftLeft A B (u ∪' u') = liftLeft A B u ∪' liftLeft A B u' := by sorry
