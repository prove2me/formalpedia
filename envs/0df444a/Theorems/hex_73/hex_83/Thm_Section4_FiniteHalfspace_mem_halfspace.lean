-- Prove2me | Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
-- name    : Section4.FiniteHalfspace.mem_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:45:57.215402+00:00
-- url     : https://prove2.me/theorems/73838bc5-53a0-5c48-a6f0-f170496e5518
-- title:
--   Finite Halfspace: mem halfspace
-- statement:
--   The Finite Halfspace construction uses the mem halfspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L41-L43
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L41-L43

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

theorem Section4.FiniteHalfspace.mem_halfspace {e : ℕ → ℝ} {b : ℕ → V →L[ℝ] ℝ} {n : ℕ} {v : V} :
    v ∈ halfspace e b n ↔ 0 ≤ e n + b n v := by sorry
