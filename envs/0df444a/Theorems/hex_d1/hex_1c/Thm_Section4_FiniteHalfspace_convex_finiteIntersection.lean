-- Prove2me | Theorems.hex_d1.hex_1c.Thm_Section4_FiniteHalfspace_convex_finiteIntersection
-- name    : Section4.FiniteHalfspace.convex_finiteIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:22.555624+00:00
-- url     : https://prove2.me/theorems/d11c4563-aec1-41aa-bb2e-6525267c3490
-- title:
--   Finite Halfspace: convex finite Intersection
-- statement:
--   The Finite Halfspace construction uses the convex finite Intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L89-L95
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L89-L95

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

theorem Section4.FiniteHalfspace.convex_finiteIntersection (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (I : Finset ℕ) :
    Convex ℝ (finiteIntersection e b I) := by sorry
