-- Prove2me | Theorems.hex_61.hex_d5.Thm_SoberonConvexBody_ShellBounds_abs_of_closedSign_ne
-- name    : SoberonConvexBody.ShellBounds.abs_of_closedSign_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:55.788166+00:00
-- url     : https://prove2.me/theorems/61d5992d-6254-530e-b1eb-76a18eac8551
-- title:
--   Shell Bounds: abs of closed Sign ne
-- statement:
--   The Shell Bounds construction uses the abs of closed Sign ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L19-L27
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L19-L27

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.abs_of_closedSign_ne (a b : Real) (h : closedSign a ≠ closedSign b) :
    |b| ≤ |a-b| := by sorry
