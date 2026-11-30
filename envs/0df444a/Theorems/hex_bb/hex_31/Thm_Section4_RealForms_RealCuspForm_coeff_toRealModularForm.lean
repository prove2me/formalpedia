-- Prove2me | Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
-- name    : Section4.RealForms.RealCuspForm.coeff_toRealModularForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:45:49.959151+00:00
-- url     : https://prove2.me/theorems/bb31fdc0-790c-5465-90ef-b11a66e5b379
-- title:
--   Real Cusp Form: coeff to Real Modular Form
-- statement:
--   The Real Cusp Form construction uses the coeff to Real Modular Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L185-L187
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L185-L187

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
variable (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
open Section4.RealForms.RealCuspForm
variable {k : ℤ}

theorem Section4.RealForms.RealCuspForm.coeff_toRealModularForm (f : RealCuspForm k) (n : ℕ) :
    RealModularForm.coeff (toRealModularForm f) n = coeff f n := by sorry

attribute [defeq] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
