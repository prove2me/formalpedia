-- Prove2me | Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
-- name    : Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:45:53.856623+00:00
-- url     : https://prove2.me/theorems/7f7410bd-dca8-5c9d-8d14-75f2c2f81531
-- title:
--   Coordinates: to Form of Form
-- statement:
--   The Coordinates construction uses the to Form of Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L238-L240
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L238-L240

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
open Section4.RealForms.RealCuspForm.Coordinates
noncomputable section

theorem Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm (f : RealCuspForm k) :
    toForm k (ofForm k f) = f := by sorry
