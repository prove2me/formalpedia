-- Prove2me | Theorems.hex_98.hex_a1.Thm_WassermanFaust_sum_pairs_of_indep
-- name    : WassermanFaust.sum_pairs_of_indep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:00.332233+00:00
-- url     : https://prove2.me/theorems/98a1cfda-9a3e-5c2e-8138-2c265b2d20ca
-- title:
--   Splitting the pair sum for independent subgraphs
-- statement:
--   If the classes of distinct `k`-subsets `K ≠ L` are independent with `P2 μ cls K L u v = q u · q v`, then the sum of `P2 μ cls K L u v` over all ordered pairs of `k`-subsets equals the diagonal sum over `K = L` plus `C(g, k)·(C(g, k) − 1)·q(u)·q(v)`, where `g` is the number of nodes.
--
--   _Role:_ a step towards the variance formulas for homogeneous independent subgraphs (Wasserman and Faust, *Social Network Analysis*, 1994). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L39-L52

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
omit [IsProbabilityMeasure μ] in

theorem WassermanFaust.sum_pairs_of_indep (q : ι → ℝ)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P2 μ cls K L u v = q u * q v) (u v : ι) :
    ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v =
      ∑ K ∈ subsets V k, P2 μ cls K K u v +
        (Fintype.card V).choose k * (((Fintype.card V).choose k - 1 : ℕ) * (q u * q v)) := by sorry
