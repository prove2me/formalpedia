-- Prove2me | Theorems.hex_6f.hex_3d.Thm_Scott1982_InfoSys_LamCon_singleton_funTok
-- name    : Scott1982.InfoSys.LamCon_singleton_funTok
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:16.787585+00:00
-- url     : https://prove2.me/theorems/6f3deced-ca96-5596-a2c7-7264bcc06605
-- title:
--   Info Sys: Lam Con singleton fun Tok
-- statement:
--   The Info Sys construction uses the Lam Con singleton fun Tok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L560-L603
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L560-L603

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

theorem Scott1982.InfoSys.LamCon_singleton_funTok (u v : List (RawLamToken α))
    (hu : LamCon A (listToFinset u)) (hv : LamCon A (listToFinset v)) :
    LamCon A ({.funTok u v} : Finset (RawLamToken α)) := by sorry
