-- Prove2me | Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
-- name    : Section4.RealForms.RealCuspForm.coe_toRealModularForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:45:54.174588+00:00
-- url     : https://prove2.me/theorems/61ebcb2b-ca27-4978-a535-e3d75d789916
-- title:
--   Real Cusp Form: coe to Real Modular Form
-- statement:
--   The Real Cusp Form construction uses the coe to Real Modular Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L180-L183
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L180-L183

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

theorem Section4.RealForms.RealCuspForm.coe_toRealModularForm (f : RealCuspForm k) :
    (toRealModularForm f : ModularForm 𝒮ℒ k) =
      CuspForm.toModularFormₗ (f : CuspForm 𝒮ℒ k) := by sorry

attribute [defeq] Section4.RealForms.RealCuspForm.coe_toRealModularForm
