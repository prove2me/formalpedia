-- Prove2me | Theorems.hex_83.hex_29.Thm_SoberonConvexBody_ShellBounds_integrable_signCharacter_restrict
-- name    : SoberonConvexBody.ShellBounds.integrable_signCharacter_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:26.300569+00:00
-- url     : https://prove2.me/theorems/83296859-e9ea-5964-a9c4-226c3f75f440
-- title:
--   Shell Bounds: integrable sign Character restrict
-- statement:
--   The Shell Bounds construction uses the integrable sign Character restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L87-L95
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L87-L95

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.integrable_signCharacter_restrict (A : Set E4) (hfin : volume A ≠ ⊤)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    Integrable (Cells.signCharacter c I) (volume.restrict A) := by sorry
