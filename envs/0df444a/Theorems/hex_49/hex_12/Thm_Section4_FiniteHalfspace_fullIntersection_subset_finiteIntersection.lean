-- Prove2me | Theorems.hex_49.hex_12.Thm_Section4_FiniteHalfspace_fullIntersection_subset_finiteIntersection
-- name    : Section4.FiniteHalfspace.fullIntersection_subset_finiteIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:02.057644+00:00
-- url     : https://prove2.me/theorems/491207ee-ca73-4256-855d-38a58d9bb1a8
-- title:
--   Finite Halfspace: full Intersection subset finite Intersection
-- statement:
--   The Finite Halfspace construction uses the full Intersection subset finite Intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L54-L58
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L54-L58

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

theorem Section4.FiniteHalfspace.fullIntersection_subset_finiteIntersection (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (I : Finset ℕ) :
    fullIntersection e b ⊆ finiteIntersection e b I := by sorry
