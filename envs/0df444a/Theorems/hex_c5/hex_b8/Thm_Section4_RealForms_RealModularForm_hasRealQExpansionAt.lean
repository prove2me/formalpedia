-- Prove2me | Theorems.hex_c5.hex_b8.Thm_Section4_RealForms_RealModularForm_hasRealQExpansionAt
-- name    : Section4.RealForms.RealModularForm.hasRealQExpansionAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:36.628212+00:00
-- url     : https://prove2.me/theorems/c5b8b41d-07ba-4979-b2b8-d944809a60ca
-- title:
--   Real Modular Form: has Real QExpansion At
-- statement:
--   The Real Modular Form construction uses the has Real QExpansion At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L112-L114
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L112-L114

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

theorem Section4.RealForms.RealModularForm.hasRealQExpansionAt (f : RealModularForm k) :
    HasRealQExpansionAt 1 (f : ModularForm 𝒮ℒ k) := by sorry
