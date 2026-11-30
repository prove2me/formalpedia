-- Prove2me | Theorems.hex_ba.hex_d0.Thm_Section4_FiniteHalfspace_isBounded_fullIntersection_of_detects
-- name    : Section4.FiniteHalfspace.isBounded_fullIntersection_of_detects
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:32.423048+00:00
-- url     : https://prove2.me/theorems/bad08167-893f-4c01-8170-c10ffb84319a
-- title:
--   Finite Halfspace: is Bounded full Intersection of detects
-- statement:
--   Under directional detection, the full intersection is bounded, before any tail hypothesis
--   is imposed.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L186-L191
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L186-L191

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

theorem Section4.FiniteHalfspace.isBounded_fullIntersection_of_detects [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0) :
    Bornology.IsBounded (fullIntersection e b) := by sorry
