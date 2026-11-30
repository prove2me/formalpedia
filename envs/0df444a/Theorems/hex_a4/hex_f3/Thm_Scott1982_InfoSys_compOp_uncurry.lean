-- Prove2me | Theorems.hex_a4.hex_f3.Thm_Scott1982_InfoSys_compOp_uncurry
-- name    : Scott1982.InfoSys.compOp_uncurry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:01.819062+00:00
-- url     : https://prove2.me/theorems/a4f3c309-e7f5-4f3d-b41d-44a5098fc074
-- title:
--   Info Sys: comp Op uncurry
-- statement:
--   The Info Sys construction uses the comp Op uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L249-L252
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L249-L252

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

theorem Scott1982.InfoSys.compOp_uncurry :
    uncurryMap (productSystem (functionSystem B C) (functionSystem A B)) A C (compOp A B C) =
      compOpUncurry A B C := by sorry
