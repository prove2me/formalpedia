-- Prove2me | Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
-- name    : Section4.FiniteHalfspace.mem_finiteIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:46:25.520052+00:00
-- url     : https://prove2.me/theorems/937be8bd-0177-4d55-a3bb-98857c11c372
-- title:
--   Finite Halfspace: mem finite Intersection
-- statement:
--   The Finite Halfspace construction uses the mem finite Intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L45-L48
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L45-L48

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

theorem Section4.FiniteHalfspace.mem_finiteIntersection {e : ℕ → ℝ} {b : ℕ → V →L[ℝ] ℝ}
    {I : Finset ℕ} {v : V} :
    v ∈ finiteIntersection e b I ↔ ∀ n ∈ I, v ∈ halfspace e b n := by sorry
