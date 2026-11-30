-- Prove2me | Theorems.hex_b2.hex_df.Thm_Section4_RealForms_EisensteinDomination_eventually_radius_mul_basisAbsSum_le_eisensteinCoeff
-- name    : Section4.RealForms.EisensteinDomination.eventually_radius_mul_basisAbsSum_le_eisensteinCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:51:47.210691+00:00
-- url     : https://prove2.me/theorems/b2df3727-bb5f-4db1-bf65-679d5387bdee
-- title:
--   Eisenstein Domination: eventually radius mul basis Abs Sum le eisenstein Coeff
-- statement:
--   On a fixed coordinate ball of radius `R`, the common basis-coefficient envelope is eventually
--   smaller than the Eisenstein coefficient.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L154-L170
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L154-L170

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

theorem Section4.RealForms.EisensteinDomination.eventually_radius_mul_basisAbsSum_le_eisensteinCoeff (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ n in atTop,
      R * basisAbsSum k n ≤ EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by sorry
