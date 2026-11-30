-- Prove2me | Theorems.hex_cc.hex_44.Thm_Section4_RealForms_NonnegativityBound_A_isGreatest_normalizedFirstNegativeIndices
-- name    : Section4.RealForms.NonnegativityBound.A_isGreatest_normalizedFirstNegativeIndices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:36:08.563806+00:00
-- url     : https://prove2.me/theorems/cc44f9bd-2f0f-44d4-a85a-e00d8eea5bc4
-- title:
--   Nonnegativity Bound: A is Greatest normalized First Negative Indices
-- statement:
--   The paper's maximum characterization: in the nontrivial range, `A(k)` is the greatest
--   index which occurs as the first negative coefficient of a normalized form.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L385-L391
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L385-L391

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.A_isGreatest_normalizedFirstNegativeIndices (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hnontrivial : HasNegativeNormalizedForm k) :
    IsGreatest (normalizedFirstNegativeIndices k) (A k) := by sorry
