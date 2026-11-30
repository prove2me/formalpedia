-- Prove2me | Theorems.hex_94.hex_0c.Thm_Scott1982_InfoSys_funInputUnion_empty
-- name    : Scott1982.InfoSys.funInputUnion_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:11:35.745417+00:00
-- url     : https://prove2.me/theorems/940ccbe0-6418-582c-bf48-45baf82a97a8
-- title:
--   Info Sys: fun Input Union empty
-- statement:
--   The Info Sys construction uses the fun Input Union empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/FunctionSpace.lean#L216-L217
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/FunctionSpace.lean#L216-L217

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

theorem Scott1982.InfoSys.funInputUnion_empty : funInputUnion A B (∅ : Finset (FunToken A B)) = ∅ := by sorry
