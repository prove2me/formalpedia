-- Prove2me | Theorems.hex_a4.hex_7e.Thm_WassermanFaust_IsBernoulli_mean_mutual
-- name    : WassermanFaust.IsBernoulli.mean_mutual
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:12.650652+00:00
-- url     : https://prove2.me/theorems/a47eeb86-5adf-5d29-9212-bbd5d19fa33d
-- title:
--   Mutual dyads
-- statement:
--   Mutual dyads: `E(M) = C(g,2) p²`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L270-L273

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.mean_mutual (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadMutual] = g.choose 2 * p ^ 2 := by sorry
