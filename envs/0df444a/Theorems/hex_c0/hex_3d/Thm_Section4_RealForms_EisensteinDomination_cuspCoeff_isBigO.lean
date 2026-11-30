-- Prove2me | Theorems.hex_c0.hex_3d.Thm_Section4_RealForms_EisensteinDomination_cuspCoeff_isBigO
-- name    : Section4.RealForms.EisensteinDomination.cuspCoeff_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:47.095794+00:00
-- url     : https://prove2.me/theorems/c03d6dba-f49b-520b-8cb5-e1ef8254dc34
-- title:
--   Eisenstein Domination: cusp Coeff is Big O
-- statement:
--   The real coefficients of an individual real cusp form satisfy Hecke's pointwise
--   `O(n^(k/2))` bound.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L29-L43
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L29-L43

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination

theorem Section4.RealForms.EisensteinDomination.cuspCoeff_isBigO (k : ℕ) (f : RealCuspForm (k : ℤ)) :
    (fun n ↦ RealCuspForm.coeff f n) =O[atTop] cuspGrowth k := by sorry
