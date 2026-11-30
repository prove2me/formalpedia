-- Prove2me | Theorems.hex_74.hex_d6.Thm_Section4_RealForms_NonnegativityBound_isNonnegativityBound_iff_A_le
-- name    : Section4.RealForms.NonnegativityBound.isNonnegativityBound_iff_A_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:42:09.346353+00:00
-- url     : https://prove2.me/theorems/74d6fb2d-d7ed-4d70-ba0d-e2fe8b0b3254
-- title:
--   Nonnegativity Bound: is Nonnegativity Bound iff A le
-- statement:
--   Complete specification of the positive endpoints which detect nonnegativity.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L230-L237
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L230-L237

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.isNonnegativityBound_iff_A_le (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) {N : ℕ} (hNpos : 0 < N) :
    IsNonnegativityBound k N ↔ A k ≤ N := by sorry
