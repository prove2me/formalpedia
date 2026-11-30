-- Prove2me | Theorems.hex_71.hex_f2.Thm_Section4_FiniteHalfspace_isCompact_fullIntersection_of_detects
-- name    : Section4.FiniteHalfspace.isCompact_fullIntersection_of_detects
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:44.883963+00:00
-- url     : https://prove2.me/theorems/71f28768-bb08-5ee0-9196-6d16eb0fcbb9
-- title:
--   Finite Halfspace: is Compact full Intersection of detects
-- statement:
--   Under directional detection, the full intersection is compact.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L194-L199
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L194-L199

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

theorem Section4.FiniteHalfspace.isCompact_fullIntersection_of_detects [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0) :
    IsCompact (fullIntersection e b) := by sorry
