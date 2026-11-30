-- Prove2me | Theorems.hex_6b.hex_f1.Thm_SoberonConvexBody_abs_measureReal_inter_sub_le_symmDiff
-- name    : SoberonConvexBody.abs_measureReal_inter_sub_le_symmDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:44.207579+00:00
-- url     : https://prove2.me/theorems/6bf1a0f9-f3b7-5222-9e5f-ab118e79062c
-- title:
--   Soberon Convex Body: abs measure Real inter sub le symm Diff
-- statement:
--   Intersecting two sets with a common test set cannot make their mass
--   difference larger than the mass of the symmetric difference.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Stability.lean#L21-L47
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Stability.lean#L21-L47

import Mathlib
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.abs_measureReal_inter_sub_le_symmDiff
    (μ : Measure E4) {A B C : Set E4}
    (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤)
    (hSD : μ (symmDiff A B) ≠ ⊤) :
    |μ.real (C ∩ A) - μ.real (C ∩ B)| ≤ μ.real (symmDiff A B) := by sorry
