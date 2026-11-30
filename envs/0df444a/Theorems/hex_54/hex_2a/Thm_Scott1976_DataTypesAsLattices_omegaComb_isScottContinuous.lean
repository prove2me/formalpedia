-- Prove2me | Theorems.hex_54.hex_2a.Thm_Scott1976_DataTypesAsLattices_omegaComb_isScottContinuous
-- name    : Scott1976.DataTypesAsLattices.omegaComb_isScottContinuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T03:56:39.005873+00:00
-- url     : https://prove2.me/theorems/542a63d5-2c1e-57b7-8817-35cc375df88d
-- title:
--   Data Types As Lattices: omega Comb is Scott Continuous
-- statement:
--   The Data Types As Lattices construction uses the omega Comb is Scott Continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1976/blob/2081973122a631d34dc74f83cfc3f7495991415b/Scott1976/DataTypesAsLattices/Lambda.lean#L427-L430
-- source:
--   https://github.com/catskillsresearch/scott1976/blob/2081973122a631d34dc74f83cfc3f7495991415b/Scott1976/DataTypesAsLattices/Lambda.lean#L427-L430

import Definitions.hex_04.hex_c9.Def_Scott1976_DataTypesAsLattices_Embedding
import Definitions.hex_1e.hex_a3.Def_Scott1976_DataTypesAsLattices_Lambda
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices

theorem Scott1976.DataTypesAsLattices.omegaComb_isScottContinuous : IsScottContinuous omegaComb := by sorry
