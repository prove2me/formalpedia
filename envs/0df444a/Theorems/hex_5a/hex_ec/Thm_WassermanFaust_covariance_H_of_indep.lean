-- Prove2me | Theorems.hex_5a.hex_ec.Thm_WassermanFaust_covariance_H_of_indep
-- name    : WassermanFaust.covariance_H_of_indep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:08.787665+00:00
-- url     : https://prove2.me/theorems/5aecd127-5dfb-5779-8c56-1f31437748b5
-- title:
--   Homogeneous, independent subgraphs: covariance
-- statement:
--   **Homogeneous, independent subgraphs: covariance.** Under the same hypotheses, `Cov(H_u, H_v) = -C(g,k) q(u) q(v)` for different classes `u ≠ v`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L73-L92

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem WassermanFaust.covariance_H_of_indep (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (q : ι → ℝ)
    (hP : ∀ K ∈ subsets V k, ∀ u, P μ cls K u = q u)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P2 μ cls K L u v = q u * q v) {u v : ι} (huv : u ≠ v) :
    cov[H k cls u, H k cls v; μ] = -((Fintype.card V).choose k * (q u * q v)) := by sorry
