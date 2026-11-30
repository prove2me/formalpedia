-- Prove2me | Theorems.hex_60.hex_fa.Thm_PvsNP_charged_gap_edges_ge_phase_bound
-- name    : PvsNP.charged_gap_edges_ge_phase_bound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:25:34.256752+00:00
-- url     : https://prove2.me/theorems/60fa6f92-35d5-4c6c-8495-620186ac3e3a
-- title:
--   Crossing costs in disjoint labeled gaps add across phases
-- statement:
--   Partition finitely many gaps into a given number of phases and give each gap a natural-number charge. Suppose the total charge in every phase is at least a common threshold. Each gap contains at least a given number of edges, these edge sets are pairwise disjoint, and every edge cost is at least the charge of its gap. The total edge cost is at least the product of the minimum gap width, number of phases, and phase threshold.
-- source:
--   Natural-number accounting for crossing sequences on a single work tape with fixed label positions.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

theorem PvsNP.charged_gap_edges_ge_phase_bound {Gap Edge : Type*} [DecidableEq Edge]
    (gaps : Finset Gap) (edges : Gap → Finset Edge)
    (period minimumWidth phaseBound : ℕ) (phase : Gap → Fin period)
    (charge : Gap → ℕ) (crossings : Edge → ℕ)
    (separated : (gaps : Set Gap).PairwiseDisjoint edges)
    (width : ∀ g ∈ gaps, minimumWidth ≤ (edges g).card)
    (eachEdge : ∀ g ∈ gaps, ∀ e ∈ edges g, charge g ≤ crossings e)
    (eachPhase : ∀ a : Fin period, phaseBound ≤ ∑ g ∈ gaps.filter (fun g => phase g = a), charge g) :
    minimumWidth * (period * phaseBound) ≤ ∑ e ∈ gaps.biUnion edges, crossings e := by sorry
