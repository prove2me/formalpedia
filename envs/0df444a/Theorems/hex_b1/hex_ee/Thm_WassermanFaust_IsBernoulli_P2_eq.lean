-- Prove2me | Theorems.hex_b1.hex_ee.Thm_WassermanFaust_IsBernoulli_P2_eq
-- name    : WassermanFaust.IsBernoulli.P2_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:10.274179+00:00
-- url     : https://prove2.me/theorems/b1ee8684-2f32-53f3-9674-7335022f0828
-- title:
--   Distinct dyads use disjoint sets of arcs, so they are independent
-- statement:
--   Distinct dyads use disjoint sets of arcs, so they are independent.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L208-L242

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.P2_eq (hX : IsBernoulli μ X p) {K L : Finset (Fin g)}
    (hK : K ∈ subsets (Fin g) 2) (hL : L ∈ subsets (Fin g) 2) (hKL : K ≠ L) (u v : IsoClass 2) :
    P2 μ (subgraphClass 2 X) K L u v = dyadProb p u * dyadProb p v := by sorry
