-- Prove2me | Theorems.hex_c0.hex_92.Thm_Section4_RealForms_EisensteinDomination_eventually_nonneg_on_closedBall
-- name    : Section4.RealForms.EisensteinDomination.eventually_nonneg_on_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:51:24.736606+00:00
-- url     : https://prove2.me/theorems/c092c2a2-6dc7-55c5-b2ac-e6fa25f93770
-- title:
--   Eisenstein Domination: eventually nonneg on closed Ball
-- statement:
--   For every nonnegative radius, all sufficiently late normalized Eisenstein-plus-cusp
--   coefficients are nonnegative, uniformly over the corresponding coordinate ball.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L189-L201
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L189-L201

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

theorem Section4.RealForms.EisensteinDomination.eventually_nonneg_on_closedBall (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, ∀ v : RealCuspForm.Coordinates.Space (k : ℤ),
      v ∈ closedBall 0 R →
        0 ≤ EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n +
          RealCuspForm.Coordinates.coeffContinuous n v := by sorry
