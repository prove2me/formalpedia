-- Prove2me | Theorems.hex_b6.hex_2d.Thm_WassermanFaust_IsBernoulli_covariance_asym_null
-- name    : WassermanFaust.IsBernoulli.covariance_asym_null
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:43.848113+00:00
-- url     : https://prove2.me/theorems/b62d37ca-5d4b-563a-bcc2-7e0b2835eb19
-- title:
--   Cov(A, N) = -C(g,2) 2p(1-p) (1-p)²
-- statement:
--   `Cov(A, N) = -C(g,2) 2p(1-p) (1-p)²`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L313-L317

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.covariance_asym_null (hX : IsBernoulli μ X p) :
    cov[H 2 (subgraphClass 2 X) dyadAsym, H 2 (subgraphClass 2 X) dyadNull; μ] =
      -(g.choose 2 * (2 * p * (1 - p) * (1 - p) ^ 2)) := by sorry
