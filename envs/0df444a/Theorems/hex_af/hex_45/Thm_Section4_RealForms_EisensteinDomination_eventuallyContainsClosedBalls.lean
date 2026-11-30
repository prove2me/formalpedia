-- Prove2me | Theorems.hex_af.hex_45.Thm_Section4_RealForms_EisensteinDomination_eventuallyContainsClosedBalls
-- name    : Section4.RealForms.EisensteinDomination.eventuallyContainsClosedBalls
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:33.977589+00:00
-- url     : https://prove2.me/theorems/af455107-a72d-5762-9a30-54a648bcecdf
-- title:
--   Eisenstein Domination: eventually Contains Closed Balls
-- statement:
--   The exact eventual-tail hypothesis required by `FiniteHalfspace.exists_finite_reduction` for
--   the Task 4 Euclidean coordinate model.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L205-L213
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L205-L213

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

theorem Section4.RealForms.EisensteinDomination.eventuallyContainsClosedBalls (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    FiniteHalfspace.EventuallyContainsClosedBalls
      (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
      (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ))) := by sorry
