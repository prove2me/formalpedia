-- Prove2me | Theorems.hex_b0.hex_d7.Thm_Scott1982_InfoSys_expFunctor_obj
-- name    : Scott1982.InfoSys.expFunctor_obj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:25:09.07741+00:00
-- url     : https://prove2.me/theorems/b0d737a2-f0fd-4a0a-a376-fa4070340acf
-- title:
--   Info Sys: exp Functor obj
-- statement:
--   The Info Sys construction uses the exp Functor obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid77.lean#L428-L430
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid77.lean#L428-L430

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

theorem Scott1982.InfoSys.expFunctor_obj (A Z : InfoSysObj.{u}) :
    (expFunctor A).obj Z = InfoSysObj.exp A Z := by sorry
