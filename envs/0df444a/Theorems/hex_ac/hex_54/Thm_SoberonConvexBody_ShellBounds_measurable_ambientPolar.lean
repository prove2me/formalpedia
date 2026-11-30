-- Prove2me | Theorems.hex_ac.hex_54.Thm_SoberonConvexBody_ShellBounds_measurable_ambientPolar
-- name    : SoberonConvexBody.ShellBounds.measurable_ambientPolar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:25.555046+00:00
-- url     : https://prove2.me/theorems/ac5401a0-5e32-570e-9354-3edef30aa64e
-- title:
--   Shell Bounds: measurable ambient Polar
-- statement:
--   The Shell Bounds construction uses the measurable ambient Polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L26-L28
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L26-L28

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.measurable_ambientPolar : Measurable ambientPolar := by sorry
