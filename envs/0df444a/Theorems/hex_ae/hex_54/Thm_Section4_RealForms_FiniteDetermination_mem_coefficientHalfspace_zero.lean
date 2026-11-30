-- Prove2me | Theorems.hex_ae.hex_54.Thm_Section4_RealForms_FiniteDetermination_mem_coefficientHalfspace_zero
-- name    : Section4.RealForms.FiniteDetermination.mem_coefficientHalfspace_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:39.296113+00:00
-- url     : https://prove2.me/theorems/ae548389-8482-4b08-9844-6f3096b94663
-- title:
--   Finite Determination: mem coefficient Halfspace zero
-- statement:
--   The index-zero affine inequality is automatic: both coordinate descriptions are normalized
--   at constant coefficient one.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L147-L154
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L147-L154

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.mem_coefficientHalfspace_zero (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    v ∈ coefficientHalfspace k hkpos hk4 0 := by sorry
