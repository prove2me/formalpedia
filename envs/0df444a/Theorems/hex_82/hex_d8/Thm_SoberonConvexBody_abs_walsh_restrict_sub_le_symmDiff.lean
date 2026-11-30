-- Prove2me | Theorems.hex_82.hex_d8.Thm_SoberonConvexBody_abs_walsh_restrict_sub_le_symmDiff
-- name    : SoberonConvexBody.abs_walsh_restrict_sub_le_symmDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:40.357132+00:00
-- url     : https://prove2.me/theorems/82d8f178-8d1e-532c-bf2d-8168a5346f35
-- title:
--   Soberon Convex Body: abs walsh restrict sub le symm Diff
-- statement:
--   Integral Walsh coefficients obey the same symmetric-difference estimate.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Stability.lean#L113-L130
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Stability.lean#L113-L130

import Mathlib
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.abs_walsh_restrict_sub_le_symmDiff
    {A B : Set E4} (c : HyperplaneCfg) (I : Walsh4.Index)
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤)
    (hSD : volume (symmDiff A B) ≠ ⊤) :
    |walsh (volume.restrict A) c I - walsh (volume.restrict B) c I| ≤
      16 * volume.real (symmDiff A B) := by sorry
