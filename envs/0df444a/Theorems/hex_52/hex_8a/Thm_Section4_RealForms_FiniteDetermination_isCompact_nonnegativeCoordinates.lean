-- Prove2me | Theorems.hex_52.hex_8a.Thm_Section4_RealForms_FiniteDetermination_isCompact_nonnegativeCoordinates
-- name    : Section4.RealForms.FiniteDetermination.isCompact_nonnegativeCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:50.487898+00:00
-- url     : https://prove2.me/theorems/528a0b20-ce21-46a0-b9a6-d781f614ae49
-- title:
--   Finite Determination: is Compact nonnegative Coordinates
-- statement:
--   The full nonnegative-coordinate set is compact.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L189-L195
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L189-L195

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.isCompact_nonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    IsCompact (nonnegativeCoordinates k hkpos hk4) := by sorry
