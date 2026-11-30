-- Prove2me | Theorems.hex_d9.hex_6f.Thm_Section4_RealForms_NonnegativityBound_normalized_firstNegativeAt_le_A
-- name    : Section4.RealForms.NonnegativityBound.normalized_firstNegativeAt_le_A
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:19:51.130188+00:00
-- url     : https://prove2.me/theorems/d96f0f5f-0991-4e14-a938-45ff3bc48d92
-- title:
--   Nonnegativity Bound: normalized first Negative At le A
-- statement:
--   Every first negative index of a normalized form is at most `A(k)`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L276-L286
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L276-L286

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.normalized_firstNegativeAt_le_A (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) {f : NormalizedRealModularForm (k : ℤ)} {n : ℕ}
    (hn : NormalizedFirstNegativeAt f n) : n ≤ A k := by sorry
