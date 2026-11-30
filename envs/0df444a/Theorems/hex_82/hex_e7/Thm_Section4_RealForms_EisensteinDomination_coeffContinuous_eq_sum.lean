-- Prove2me | Theorems.hex_82.hex_e7.Thm_Section4_RealForms_EisensteinDomination_coeffContinuous_eq_sum
-- name    : Section4.RealForms.EisensteinDomination.coeffContinuous_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:59.136342+00:00
-- url     : https://prove2.me/theorems/82e7b4a0-952e-5bcc-8fc7-15efe193754d
-- title:
--   Eisenstein Domination: coeff Continuous eq sum
-- statement:
--   A coordinate coefficient is the corresponding linear combination of the coefficients of the
--   standard coordinate vectors.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L80-L85
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L80-L85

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

theorem Section4.RealForms.EisensteinDomination.coeffContinuous_eq_sum (k n : ℕ)
    (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    RealCuspForm.Coordinates.coeffContinuous n v =
      ∑ i : Fin (RealCuspForm.Coordinates.dimension (k : ℤ)), v i * basisCoeff k i n := by sorry
