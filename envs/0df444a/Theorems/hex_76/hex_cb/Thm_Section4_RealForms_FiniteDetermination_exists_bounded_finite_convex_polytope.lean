-- Prove2me | Theorems.hex_76.hex_cb.Thm_Section4_RealForms_FiniteDetermination_exists_bounded_finite_convex_polytope
-- name    : Section4.RealForms.FiniteDetermination.exists_bounded_finite_convex_polytope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:03.44234+00:00
-- url     : https://prove2.me/theorems/76cb5777-5358-476f-9955-400108b887f1
-- title:
--   Finite Determination: exists bounded finite convex polytope
-- statement:
--   The Section 4 nonnegative-coordinate set is the intersection of finitely many
--   positive-index coefficient half-spaces.  The finite intersection is bounded, compact, and
--   convex, giving the precise mathlib formulation of a bounded finite convex polytope.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L200-L237
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L200-L237

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.exists_bounded_finite_convex_polytope (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ A : Finset ℕ,
      (∀ n ∈ A, 0 < n) ∧
      Bornology.IsBounded (finiteNonnegativeCoordinates k hkpos hk4 A) ∧
      IsCompact (finiteNonnegativeCoordinates k hkpos hk4 A) ∧
      Convex ℝ (finiteNonnegativeCoordinates k hkpos hk4 A) ∧
      finiteNonnegativeCoordinates k hkpos hk4 A =
        nonnegativeCoordinates k hkpos hk4 := by sorry
