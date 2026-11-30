-- Prove2me | Theorems.hex_d3.hex_47.Thm_Section4_RealForms_EisensteinDomination_cuspGrowth_eq_pow
-- name    : Section4.RealForms.EisensteinDomination.cuspGrowth_eq_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:51:05.324861+00:00
-- url     : https://prove2.me/theorems/d3475c2d-dd59-4a4d-bc36-cf90d27effe9
-- title:
--   Eisenstein Domination: cusp Growth eq pow
-- statement:
--   At an admissible weight, the real exponent in the cusp bound is the natural exponent
--   `k / 2`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L115-L123
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L115-L123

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

theorem Section4.RealForms.EisensteinDomination.cuspGrowth_eq_pow (k : ℕ) (hk4 : k % 4 = 0) (n : ℕ) :
    cuspGrowth k n = (n : ℝ) ^ (k / 2) := by sorry
