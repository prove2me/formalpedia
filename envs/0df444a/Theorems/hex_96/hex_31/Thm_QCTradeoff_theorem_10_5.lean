-- Prove2me | Theorems.hex_96.hex_31.Thm_QCTradeoff_theorem_10_5
-- name    : QCTradeoff.theorem_10_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:32.3712+00:00
-- url     : https://prove2.me/theorems/9631ef19-19d0-5a00-b0c6-f1fdd8fe1f13
-- title:
--   Theorem 10.5 — infinite AVS: $Q^*(R,\mathcal P)=\sup_{P\in\mathrm{conv}(\mathcal P)}M(P,R)$
-- statement:
--   For an infinite arbitrarily varying source $(\Omega,\mathcal P,\phi)$, $\mathcal P$ a set of probability measures on $\Omega$, and $R\ge0$,
--   $$Q^*(R,\mathcal P)=M(\mathcal P,R)=\sup_{P\in Q}M(P,R),\qquad Q=\mathrm{conv}(\mathcal P),$$
--   where the AVS fidelity is required for every product $P_1\otimes\cdots\otimes P_n$ with $P_k\in\mathcal P$.
--
--   Differences from the source:
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: conv(P), the convex hull of a set of probability measures → finite mixtures Σ_k w_k P_k with P_k ∈ P, w_k ≥ 0, Σ w_k = 1; reason: the convex hull of a set is its set of finite convex combinations
--   - encoding: Markov-kernel encoder Ωⁿ → S(H_B) × Ω_C (Eq. (128)) and the averaged output (131) → a measurable classical-quantum encoding ω̄ ↦ Σ_j p(j|ω̄) ω_{ω̄,j} ⊗ |j⟩⟨j| (the barycenter of the kernel); reason: the decoder is linear, so the fidelity (132) depends on the kernel only through this barycentric state; each such state is the output of a kernel
--   - encoding: M(E, R) and the information quantities, real or +∞ → values in [0, ∞] (ℝ≥0∞); Q*(R) compared through ENNReal.ofReal; reason: S(A : C) may be +∞ (p. 38); Q*(R) ≥ 0, so ofReal is injective on its range
--   - reading: S(A : B|C) = ∫ q(dj) S(∫ q(dω|j) |ϕ_ω⟩⟨ϕ_ω|) with the Bayesian kernel q(·|j) on Ω → the barycenter of the conditional law of the state ϕ_ω given j (Measure.condKernel of the joint law of (j, ϕ_ω) on Ω_C × S(H)); reason: the integral of ϕ_ω against q(dω|j) is the barycenter of the image law of ϕ under q(·|j); disintegrating on the standard Borel state space needs no assumption on Ω
--   - encoding: measurable ϕ : Ω → P(H) ⊂ S(H) → ϕ : Ω → matrices, each a rank-one projector |v⟩⟨v| of a unit vector, entrywise measurable; reason: the Borel structure of the finite-dimensional state space is that of its entries
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 10.5, p. 43

import Mathlib
import Definitions.hex_2d.hex_6c.Def_QCTradeoff_InfiniteSource

set_option autoImplicit false

open Matrix
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QCTradeoff

/-- **Theorem 10.5** (arXiv:quant-ph/0204038v1, p. 43). For an infinite arbitrarily varying source
`(Ω, 𝒫, ϕ)` with `𝒫` a set of probability measures on `Ω` and `R ≥ 0`,
`Q*(R, 𝒫) = M(𝒫, R) = sup_{P ∈ conv(𝒫)} M((Ω, P, ϕ), R)`. -/
theorem theorem_10_5 {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (PS : Set (Measure Ω)) (hPS : ∀ μ ∈ PS, IsProbabilityMeasure μ) (ϕ : Ω → Matrix H H ℂ)
    (hϕ : IsPureSourceMap ϕ) (R : ℝ) (hR : 0 ≤ R) :
    ENNReal.ofReal (QstarInfAVS PS ϕ R) = MInfAVS PS ϕ R := by sorry

end QCTradeoff
