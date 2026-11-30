-- Prove2me | Theorems.hex_67.hex_4e.Thm_Section4_RealForms_NonnegativityBound_not_isNonnegativityBound_of_lt_A
-- name    : Section4.RealForms.NonnegativityBound.not_isNonnegativityBound_of_lt_A
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:28:06.467448+00:00
-- url     : https://prove2.me/theorems/674e78df-d0bf-44c6-a04b-9fc6e2c6fae0
-- title:
--   Nonnegativity Bound: not is Nonnegativity Bound of lt A
-- statement:
--   No smaller positive endpoint detects nonnegativity.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L222-L227
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L222-L227

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.not_isNonnegativityBound_of_lt_A (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) {N : ℕ} (hNpos : 0 < N) (hNA : N < A k) :
    ¬ IsNonnegativityBound k N := by sorry
