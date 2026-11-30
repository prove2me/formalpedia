-- Prove2me | Theorems.hex_a8.hex_5d.Thm_Scott1982_InfoSys_funOutputUnion_empty
-- name    : Scott1982.InfoSys.funOutputUnion_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:11:52.981128+00:00
-- url     : https://prove2.me/theorems/a85db306-a636-4258-9938-84cbb78bded3
-- title:
--   Info Sys: fun Output Union empty
-- statement:
--   The Info Sys construction uses the fun Output Union empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/FunctionSpace.lean#L219-L220
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/FunctionSpace.lean#L219-L220

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.funOutputUnion_empty : funOutputUnion A B (∅ : Finset (FunToken A B)) = ∅ := by sorry
