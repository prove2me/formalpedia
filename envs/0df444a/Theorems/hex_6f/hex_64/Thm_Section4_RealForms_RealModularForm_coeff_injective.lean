-- Prove2me | Theorems.hex_6f.hex_64.Thm_Section4_RealForms_RealModularForm_coeff_injective
-- name    : Section4.RealForms.RealModularForm.coeff_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:29.221163+00:00
-- url     : https://prove2.me/theorems/6f647573-7cf2-585d-9402-6bfb6aa4768f
-- title:
--   Real Modular Form: coeff injective
-- statement:
--   The complete real coefficient sequence is injective.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L130-L132
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L130-L132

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
open Section4.RealForms.RealModularForm
variable {k : ℤ}

theorem Section4.RealForms.RealModularForm.coeff_injective : Function.Injective (fun f : RealModularForm k ↦ coeff f) := by sorry
