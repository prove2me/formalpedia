-- Prove2me | Theorems.hex_7d.hex_ac.Thm_ShortPathDequant_corollary_2_2
-- name    : ShortPathDequant.corollary_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:56.70977+00:00
-- url     : https://prove2.me/theorems/7dacd55e-d6ff-5752-9172-c22873addd2c
-- title:
--   Uniform specialization of conditioning-and-search
-- statement:
--   In the setting of Theorem 2.1, let $\mu$ be the uniform distribution on $T$ and let $S$ be nonempty. Then the expected running time of repeated sample-and-search is at most
--   $$\frac{|T|}{|S|}\bigl(\tau_{\mathrm{samp}}+\tau_{\mathrm{search}}\bigr).$$
--
--   This is the form of Theorem 2.1 used throughout the paper: the running time is governed by the ratio of the conditioning set to its successful subset.
--
--   Differences from the source:
--   - generalization: each sampler invocation has expected running time τ_samp(n) → E[C_i] ≤ τ_samp for every i (sampler costs need not be identically distributed); reason: an upper bound is all the proof uses; the printed case is a special case
--   - generalization: O((|T|/|S|)(τ_samp + τ_search)) → at most (|T|/|S|)(τ_samp + τ_search) (constant 1); reason: the proof gives constant 1; the explicit bound implies the O-bound
--   - encoding: the setting's μ(S) ≥ β_n > 0 → S nonempty; reason: for uniform μ on T, μ(S) = |S|/|T| > 0 exactly when S ≠ ∅
--   - encoding: T polynomial-time testable, f polynomial-time computable, running times → costs as parameters: sampler costs C_i, search costs bounded by τ_search on T; the running time is the sum of the costs of the executed iterations, in [0, ∞]; reason: Lean has no machine model; polynomial-time testability and computability enter only through these costs
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Corollary 2.2, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Corollary 2.2** (Uniform specialization), arXiv:2604.12131v1, p. 9 (PDF 11).

In the setting of Theorem 2.1 with `μ` the uniform distribution on `T` (and a nonempty successful
set `S`, which the condition `μ(S) ≥ β_n > 0` of Theorem 2.1 forces), the expected running time
is at most `(|T|/|S|)(τ_samp + τ_search)` (the paper's `O(·)` with constant `1`). -/
theorem corollary_2_2 {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (f : α → Bool) (region : α → Finset α) (searchCost : α → ℝ≥0∞)
    (τsamp τsearch : ℝ≥0∞) (hsearch : ∀ x ∈ T, searchCost x ≤ τsearch)
    (S : Finset α) (hST : S ⊆ T) (hS : S.Nonempty) (xstar : α) (hfx : f xstar = true)
    (hreg : ∀ x ∈ S, xstar ∈ region x)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → α) (C : ℕ → Ω → ℝ≥0∞) (hX : ∀ i, Measurable (X i))
    (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun (fun i ω => (X i ω, C i ω)) P)
    (hlaw : ∀ i, P.map (X i) = uniformOn (↑T : Set α))
    (hcost : ∀ i, ∫⁻ ω, C i ω ∂P ≤ τsamp) :
    ∫⁻ ω, csSteps region f searchCost (fun i => X i ω) (fun i => C i ω) ∂P
      ≤ ((T.card : ℝ≥0∞) / S.card) * (τsamp + τsearch) := by sorry

end ShortPathDequant
