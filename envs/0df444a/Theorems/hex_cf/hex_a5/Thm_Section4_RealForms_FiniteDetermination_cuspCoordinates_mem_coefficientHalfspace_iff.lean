-- Prove2me | Theorems.hex_cf.hex_a5.Thm_Section4_RealForms_FiniteDetermination_cuspCoordinates_mem_coefficientHalfspace_iff
-- name    : Section4.RealForms.FiniteDetermination.cuspCoordinates_mem_coefficientHalfspace_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:48.13444+00:00
-- url     : https://prove2.me/theorems/cfa5f80d-1cfd-4067-af80-d2d8f559da04
-- title:
--   Finite Determination: cusp Coordinates mem coefficient Halfspace iff
-- statement:
--   Membership in the `n`th affine half-space is precisely nonnegativity of the `n`th
--   coefficient.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L128-L134
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L128-L134

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.cuspCoordinates_mem_coefficientHalfspace_iff (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) (n : ℕ) :
    EisensteinDecomposition.cuspCoordinates k hkpos hk4 f ∈
        coefficientHalfspace k hkpos hk4 n ↔
      0 ≤ NormalizedRealModularForm.coeff f n := by sorry
