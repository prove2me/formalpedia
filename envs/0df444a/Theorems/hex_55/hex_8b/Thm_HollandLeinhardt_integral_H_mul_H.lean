-- Prove2me | Theorems.hex_55.hex_8b.Thm_HollandLeinhardt_integral_H_mul_H
-- name    : HollandLeinhardt.integral_H_mul_H
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:22.705214+00:00
-- url     : https://prove2.me/theorems/558b73fd-5c53-5b3a-bd58-6e611cf348f6
-- title:
--   Second moment of subgraph counts
-- statement:
--   For subgraph counts `H k cls u` and `H k cls v` (the number of `k`-subsets whose induced subgraph is in class `u`, resp. `v`) under a probability measure `μ`, the expectation of the product is the sum, over ordered pairs `(K, L)` of `k`-subsets, of the joint probabilities `P2 μ cls K L u v` that `K` is in class `u` and `L` in class `v`.
--
--   _Role:_ a step towards the variance formulas for homogeneous independent subgraphs (Wasserman and Faust, *Social Network Analysis*, 1994). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L89-L101

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

theorem HollandLeinhardt.integral_H_mul_H [IsProbabilityMeasure μ] (u v : ι) :
    μ[H k cls u * H k cls v] =
      ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v := by sorry
