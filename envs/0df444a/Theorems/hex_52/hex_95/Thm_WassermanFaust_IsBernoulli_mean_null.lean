-- Prove2me | Theorems.hex_52.hex_95.Thm_WassermanFaust_IsBernoulli_mean_null
-- name    : WassermanFaust.IsBernoulli.mean_null
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:18.678252+00:00
-- url     : https://prove2.me/theorems/52954c07-56b3-5894-a090-ffccece237a4
-- title:
--   Null dyads
-- statement:
--   Null dyads: `E(N) = C(g,2) (1-p)²`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L291-L294

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.mean_null (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadNull] = g.choose 2 * (1 - p) ^ 2 := by sorry
