-- Prove2me | Theorems.hex_6e.hex_fb.Thm_NullConeFixedAreaComparison_regular_occupation_cutoffs_stabilize
-- name    : NullConeFixedAreaComparison.regular_occupation_cutoffs_stabilize
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T20:10:23.464683+00:00
-- url     : https://prove2.me/theorems/6efb3176-b879-54fc-af58-11e651f83d0a
-- title:
--   Joint stabilization of two cutoffs on a finite occupation sublevel
-- statement:
--   For finitely supported natural occupation labels, suppose the positive mode frequencies have a uniform positive gap and only finitely many modes lie below the chosen nonnegative budget. Then the complete energy sublevel is finite. For any two finite mode cutoffs that each eventually contain every fixed mode along the same filter, the retained energy sublevel eventually equals the full sublevel. This conditional result supplies the regular-sector count in Trial 104.
-- source:
--   https://arxiv.org/html/2611.34924v1#A4.E45

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

open Filter
open scoped Topology BigOperators

theorem NullConeFixedAreaComparison.regular_occupation_cutoffs_stabilize {Mode Cut : Type*} {f : Filter Cut}
    (frequency : Mode → ℝ) {budget gap : ℝ} (radial angular : Cut → Finset Mode)
    (hbudget : 0 ≤ budget) (hgap : 0 < gap) (gap_le : ∀ i, gap ≤ frequency i)
    (low_finite : {i | frequency i ≤ budget}.Finite)
    (hr : ∀ i, ∀ᶠ c in f, i ∈ radial c)
    (ha : ∀ i, ∀ᶠ c in f, i ∈ angular c) :
    let full : Set (Mode →₀ ℕ) :=
      {n | n.sum (fun i k => frequency i * (k : ℝ)) ≤ budget}
    full.Finite ∧
      ∀ᶠ c in f, {n | n ∈ full ∧ ∀ i ∈ n.support, i ∈ radial c ∧ i ∈ angular c} = full := by
  sorry
