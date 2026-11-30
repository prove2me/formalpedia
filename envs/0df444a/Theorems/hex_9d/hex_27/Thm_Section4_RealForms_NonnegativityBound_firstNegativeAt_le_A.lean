-- Prove2me | Theorems.hex_9d.hex_27.Thm_Section4_RealForms_NonnegativityBound_firstNegativeAt_le_A
-- name    : Section4.RealForms.NonnegativityBound.firstNegativeAt_le_A
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:28:42.159801+00:00
-- url     : https://prove2.me/theorems/9d27d145-3f12-4901-99cf-fb01c1b24c7b
-- title:
--   Nonnegativity Bound: first Negative At le A
-- statement:
--   Every first negative index of an arbitrary real modular form is at most `A(k)`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L517-L528
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L517-L528

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.firstNegativeAt_le_A (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    {f : RealModularForm (k : ℤ)} {n : ℕ} (hn : FirstNegativeAt f n) :
    n ≤ A k := by sorry
