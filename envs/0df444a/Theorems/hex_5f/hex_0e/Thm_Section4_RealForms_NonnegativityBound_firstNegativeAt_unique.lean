-- Prove2me | Theorems.hex_5f.hex_0e.Thm_Section4_RealForms_NonnegativityBound_firstNegativeAt_unique
-- name    : Section4.RealForms.NonnegativityBound.firstNegativeAt_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:41:56.881992+00:00
-- url     : https://prove2.me/theorems/5f0e1c5f-4aa0-52d7-b010-9032d4de171c
-- title:
--   Nonnegativity Bound: first Negative At unique
-- statement:
--   The Nonnegativity Bound construction uses the first Negative At unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L257-L262
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L257-L262

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.firstNegativeAt_unique {k : ℤ} {f : RealModularForm k} {m n : ℕ}
    (hm : FirstNegativeAt f m) (hn : FirstNegativeAt f n) : m = n := by sorry
