-- Prove2me | Theorems.hex_82.hex_1d.Thm_Section4_RealForms_NonnegativityBound_exists_normalized_firstNegativeAt_A_of_twelve_le
-- name    : Section4.RealForms.NonnegativityBound.exists_normalized_firstNegativeAt_A_of_twelve_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:51:03.933392+00:00
-- url     : https://prove2.me/theorems/821de1d4-bfda-4d4d-9f4e-a910b1ecb75d
-- title:
--   Nonnegativity Bound: exists normalized first Negative At A of twelve le
-- statement:
--   In every admissible weight at least twelve, a normalized form has its first negative
--   coefficient exactly at `A(k)`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L395-L400
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L395-L400

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.exists_normalized_firstNegativeAt_A_of_twelve_le (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hk12 : 12 ≤ k) :
    ∃ f : NormalizedRealModularForm (k : ℤ),
      NormalizedFirstNegativeAt f (A k) := by sorry
