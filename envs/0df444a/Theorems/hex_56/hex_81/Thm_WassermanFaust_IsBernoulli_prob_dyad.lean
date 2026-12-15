-- Prove2me | Theorems.hex_56.hex_81.Thm_WassermanFaust_IsBernoulli_prob_dyad
-- name    : WassermanFaust.IsBernoulli.prob_dyad
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:08.708753+00:00
-- url     : https://prove2.me/theorems/5681c40a-3981-55b0-be15-362df31888c3
-- title:
--   Each dyad has type u with probability dyadProb p u
-- statement:
--   Each dyad has type `u` with probability `dyadProb p u`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L177-L195

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.prob_dyad (hX : IsBernoulli μ X p) {a b : Fin g} (hab : a ≠ b)
    (u : IsoClass 2) :
    μ.real {ω | dyadOf (X ω a b) (X ω b a) = u} = dyadProb p u := by sorry
