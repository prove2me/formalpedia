-- Prove2me | Theorems.hex_6f.hex_37.Thm_Section4_FiniteHalfspace_exists_bounded_finiteIntersection
-- name    : Section4.FiniteHalfspace.exists_bounded_finiteIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:31.328967+00:00
-- url     : https://prove2.me/theorems/6f37bdcc-b3e6-46eb-ab28-0930f99f4d27
-- title:
--   Finite Halfspace: exists bounded finite Intersection
-- statement:
--   If the linear parts of the inequalities detect every nonzero direction negatively, then
--   some finite collection of the affine half-spaces already has bounded intersection.
--
--   The proof covers the unit sphere by the open sets on which one of the functionals is negative,
--   extracts a finite subcover, and uses compactness once more to obtain a uniform negative margin.
--   The argument also covers zero-dimensional spaces: in that case the unit sphere is empty and the
--   intersection is automatically contained in every sufficiently large ball.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L118-L182
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L118-L182

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Section4.FiniteHalfspace.exists_bounded_finiteIntersection [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0) :
    ∃ I : Finset ℕ, Bornology.IsBounded (finiteIntersection e b I) := by sorry
