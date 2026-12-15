-- Prove2me | Theorems.hex_be.hex_66.Thm_WassermanFaust_variance_H_of_indep
-- name    : WassermanFaust.variance_H_of_indep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:00.334877+00:00
-- url     : https://prove2.me/theorems/be663b5e-58b6-57b3-aa6b-baf274c77824
-- title:
--   Homogeneous, independent subgraphs: variance
-- statement:
--   **Homogeneous, independent subgraphs: variance.** If every `k`-subgraph is in class `u` with probability `q u`, and the classes of distinct subgraphs are independent, then `Var(H_u) = C(g,k) q(u)(1 - q(u))`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L54-L71

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem WassermanFaust.variance_H_of_indep (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (q : ι → ℝ)
    (hP : ∀ K ∈ subsets V k, ∀ u, P μ cls K u = q u)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P2 μ cls K L u v = q u * q v) (u : ι) :
    Var[H k cls u; μ] = (Fintype.card V).choose k * (q u * (1 - q u)) := by sorry
