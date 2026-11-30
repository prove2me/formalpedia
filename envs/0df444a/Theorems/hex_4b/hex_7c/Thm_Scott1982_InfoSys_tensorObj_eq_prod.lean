-- Prove2me | Theorems.hex_4b.hex_7c.Thm_Scott1982_InfoSys_tensorObj_eq_prod
-- name    : Scott1982.InfoSys.tensorObj_eq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:25:09.858357+00:00
-- url     : https://prove2.me/theorems/4b7c51f5-0211-4d0c-b8b5-958998f34fae
-- title:
--   Info Sys: tensor Obj eq prod
-- statement:
--   The Info Sys construction uses the tensor Obj eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid77.lean#L190-L190
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid77.lean#L190-L190

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Definitions.hex_c7.hex_f3.Def_Scott1982_Factoid77
set_option autoImplicit true
universe u
open Scott1982
open Scott1982.Constructive
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Scott1982.InfoSys
attribute [instance] InfoSysObj.decEq
open ApproximableMap

theorem Scott1982.InfoSys.tensorObj_eq_prod (A Y : InfoSysObj.{u}) : A ⊗ Y = InfoSysObj.prod A Y := by sorry
