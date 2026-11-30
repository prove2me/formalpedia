-- Prove2me | Theorems.hex_5d.hex_d0.Thm_Section4_RealForms_FiniteDetermination_convex_nonnegativeCoordinates
-- name    : Section4.RealForms.FiniteDetermination.convex_nonnegativeCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:57:56.150076+00:00
-- url     : https://prove2.me/theorems/5dd0468e-3514-5995-860a-dcfc4bbb57d1
-- title:
--   Finite Determination: convex nonnegative Coordinates
-- statement:
--   The full nonnegative-coordinate set is convex.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L171-L176
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L171-L176

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.convex_nonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    Convex ℝ (nonnegativeCoordinates k hkpos hk4) := by sorry
