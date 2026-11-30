-- Prove2me | Theorems.hex_ab.hex_b4.Thm_Section4_RealForms_EisensteinDecomposition_eq_eisenstein_add_coordinates
-- name    : Section4.RealForms.EisensteinDecomposition.eq_eisenstein_add_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:00.590658+00:00
-- url     : https://prove2.me/theorems/abb49bc2-dda1-4028-8ddc-e1b9b15a14ba
-- title:
--   Eisenstein Decomposition: eq eisenstein add coordinates
-- statement:
--   The invariant Eisenstein-cusp decomposition transported to Euclidean coordinates.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L152-L157
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L152-L157

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition

theorem Section4.RealForms.EisensteinDecomposition.eq_eisenstein_add_coordinates (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) :
    f.1 = eisenstein k hkpos hk4 + RealCuspForm.toRealModularForm
      (RealCuspForm.Coordinates.toForm (k : ℤ) (cuspCoordinates k hkpos hk4 f)) := by sorry
