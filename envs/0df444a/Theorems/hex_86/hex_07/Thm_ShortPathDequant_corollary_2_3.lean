-- Prove2me | Theorems.hex_86.hex_07.Thm_ShortPathDequant_corollary_2_3
-- name    : ShortPathDequant.corollary_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:10.936267+00:00
-- url     : https://prove2.me/theorems/8607f80a-7020-5e5e-b96c-81f05f190a1e
-- title:
--   Rejection-sampling form of conditioning-and-search
-- statement:
--   In the setting of Theorem 2.1, let $\mu$ be uniform on $T$, sampled by rejection sampling from the finite ambient space $\Omega_n$: draw independent uniform points of $\Omega_n$ until one lies in $T$. Each raw sample, together with its membership test, costs $p$. If the searches of the regions $N(x)$, $x\in T$, cost at most $\tau_{\mathrm{search}}$, $S\subseteq T$ is nonempty and $x^*\in N(x)$ with $f(x^*)=1$ for all $x\in S$, then the expected running time is at most
--   $$\frac{|\Omega_n|}{|S|}\,p+\frac{|T|}{|S|}\,\tau_{\mathrm{search}}.$$
--
--   This is the version applied to the cube $\{-1,1\}^n$ in all concrete algorithms of the paper.
--
--   Differences from the source:
--   - generalization: O((|Ω_n|/|S|) poly(n) + (|T|/|S|) τ_search(n)) → at most (|Ω_n|/|S|) poly(n) + (|T|/|S|) τ_search(n) (constant 1); reason: the proof gives constant 1; the explicit bound implies the O-bound
--   - encoding: each raw sample and membership test costs poly(n) → each executed raw sample costs a parameter p; the process is the sequence of raw uniform samples; reason: the cost p(n) is a parameter of the bound; Lean has no machine model
--   - encoding: S of positive μ-mass (setting of Theorem 2.1) → S nonempty; reason: μ uniform on T, so μ(S) > 0 iff S ≠ ∅
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Corollary 2.3, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Corollary 2.3** (Rejection-sampling form), arXiv:2604.12131v1, p. 9 (PDF 11).

The uniform distribution on `T` is sampled by rejection sampling from the finite ambient space
`α = Ω_n`: independent uniform raw samples `z 0, z 1, …` of `α`, each raw sample and its membership
test in `T` costing `p`. With the search costs bounded by `τ_search` on `T`, a nonempty `S ⊆ T`,
`f(x*) = 1` and `x* ∈ N(x)` for every `x ∈ S`, the expected running time is at most
`(|Ω_n|/|S|) p + (|T|/|S|) τ_search` (the paper's `O(·)` with constant `1`). -/
theorem corollary_2_3 {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (f : α → Bool) (region : α → Finset α) (searchCost : α → ℝ≥0∞)
    (τsearch : ℝ≥0∞) (hsearch : ∀ x ∈ T, searchCost x ≤ τsearch)
    (S : Finset α) (hST : S ⊆ T) (hS : S.Nonempty) (xstar : α) (hfx : f xstar = true)
    (hreg : ∀ x ∈ S, xstar ∈ region x) (p : ℝ≥0∞)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → α) (hZ : IsUniformSource P Z) :
    ∫⁻ ω, rsSteps T region f p searchCost (fun j => Z j ω) ∂P
      ≤ ((Fintype.card α : ℝ≥0∞) / S.card) * p + ((T.card : ℝ≥0∞) / S.card) * τsearch := by sorry

end ShortPathDequant
