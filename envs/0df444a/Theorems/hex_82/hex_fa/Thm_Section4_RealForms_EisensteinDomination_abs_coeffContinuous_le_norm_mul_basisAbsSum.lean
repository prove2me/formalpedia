-- Prove2me | Theorems.hex_82.hex_fa.Thm_Section4_RealForms_EisensteinDomination_abs_coeffContinuous_le_norm_mul_basisAbsSum
-- name    : Section4.RealForms.EisensteinDomination.abs_coeffContinuous_le_norm_mul_basisAbsSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:51:03.085656+00:00
-- url     : https://prove2.me/theorems/82fa0e74-e13e-5cd2-b099-a35b3bcdcfe1
-- title:
--   Eisenstein Domination: abs coeff Continuous le norm mul basis Abs Sum
-- statement:
--   The absolute value of any coordinate coefficient is bounded by the coordinate norm times the
--   finite sum of the absolute values of the standard-coordinate coefficients.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L89-L108
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L89-L108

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

theorem Section4.RealForms.EisensteinDomination.abs_coeffContinuous_le_norm_mul_basisAbsSum (k n : ℕ)
    (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    |RealCuspForm.Coordinates.coeffContinuous n v| ≤ ‖v‖ * basisAbsSum k n := by sorry
