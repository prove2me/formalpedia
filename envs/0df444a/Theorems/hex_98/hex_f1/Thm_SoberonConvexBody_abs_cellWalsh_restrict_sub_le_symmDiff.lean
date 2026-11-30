-- Prove2me | Theorems.hex_98.hex_f1.Thm_SoberonConvexBody_abs_cellWalsh_restrict_sub_le_symmDiff
-- name    : SoberonConvexBody.abs_cellWalsh_restrict_sub_le_symmDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:00.583495+00:00
-- url     : https://prove2.me/theorems/98f1ad7c-425e-4f6c-aeff-09d54aba9016
-- title:
--   Soberon Convex Body: abs cell Walsh restrict sub le symm Diff
-- statement:
--   Stability of the finite Walsh transform.  The factor 16 is intentionally
--   crude; its value is irrelevant for an `O(eps^2)` argument.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Stability.lean#L68-L110
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Stability.lean#L68-L110

import Mathlib
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.abs_cellWalsh_restrict_sub_le_symmDiff
    {A B : Set E4} (c : HyperplaneCfg) (I : Walsh4.Index)
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤)
    (hSD : volume (symmDiff A B) ≠ ⊤) :
    |Cells.cellWalsh (volume.restrict A) c I -
      Cells.cellWalsh (volume.restrict B) c I| ≤
      16 * volume.real (symmDiff A B) := by sorry
