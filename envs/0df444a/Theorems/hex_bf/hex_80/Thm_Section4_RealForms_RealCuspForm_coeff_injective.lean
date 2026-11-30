-- Prove2me | Theorems.hex_bf.hex_80.Thm_Section4_RealForms_RealCuspForm_coeff_injective
-- name    : Section4.RealForms.RealCuspForm.coeff_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:50.46354+00:00
-- url     : https://prove2.me/theorems/bf80dc22-cc4b-41ad-9281-fcc8e73bf0f2
-- title:
--   Real Cusp Form: coeff injective
-- statement:
--   The complete real coefficient sequence is injective on real cusp forms.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L203-L205
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L203-L205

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

theorem Section4.RealForms.RealCuspForm.coeff_injective : Function.Injective (fun f : RealCuspForm k ↦ coeff f) := by sorry
