-- Prove2me | Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
-- name    : Section4.FiniteHalfspace.mem_fullIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:46:21.984436+00:00
-- url     : https://prove2.me/theorems/b1bcfe25-e46d-4546-8669-1bbdbe118cd9
-- title:
--   Finite Halfspace: mem full Intersection
-- statement:
--   The Finite Halfspace construction uses the mem full Intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L50-L52
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L50-L52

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

theorem Section4.FiniteHalfspace.mem_fullIntersection {e : ℕ → ℝ} {b : ℕ → V →L[ℝ] ℝ} {v : V} :
    v ∈ fullIntersection e b ↔ ∀ n, v ∈ halfspace e b n := by sorry
