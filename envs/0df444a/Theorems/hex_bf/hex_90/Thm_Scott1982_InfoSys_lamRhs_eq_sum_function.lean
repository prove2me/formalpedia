-- Prove2me | Theorems.hex_bf.hex_90.Thm_Scott1982_InfoSys_lamRhs_eq_sum_function
-- name    : Scott1982.InfoSys.lamRhs_eq_sum_function
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:25:26.712133+00:00
-- url     : https://prove2.me/theorems/bf90fae2-4e44-44a0-b861-5991b0d47a7a
-- title:
--   Info Sys: lam Rhs eq sum function
-- statement:
--   The Info Sys construction uses the lam Rhs eq sum function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2422-L2424
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2422-L2424

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.lamRhs_eq_sum_function :
    lamRhs A = sumSystem A (functionSystem (lambdaSystem A) (lambdaSystem A)) := by sorry
