-- Prove2me | Theorems.hex_c3.hex_6a.Thm_Section4_RealForms_NonnegativityBound_exists_firstNegativeAt
-- name    : Section4.RealForms.NonnegativityBound.exists_firstNegativeAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:35:57.244103+00:00
-- url     : https://prove2.me/theorems/c36a0de6-7368-44ef-9546-3cd522e59ce9
-- title:
--   Nonnegativity Bound: exists first Negative At
-- statement:
--   The Nonnegativity Bound construction uses the exists first Negative At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L249-L255
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L249-L255

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.exists_firstNegativeAt {k : ℤ} (f : RealModularForm k)
    (hnegative : ∃ n, RealModularForm.coeff f n < 0) :
    ∃ n, FirstNegativeAt f n := by sorry
