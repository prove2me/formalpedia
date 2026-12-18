-- Prove2me | Theorems.hex_a3.hex_0b.Thm_StochGameMemory_pure_mixture_gamma
-- name    : StochGameMemory.pure_mixture_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:21:32.865722+00:00
-- url     : https://prove2.me/theorems/a30b326f-babb-5b6f-89f8-525a9f6378cd
-- title:
--   Kuhn: a uniform mixture of pure $(m_t)$-based strategies is behavioral
-- statement:
--   Let $\Gamma$ be a finite stochastic game, $(m_t)$ a memory process with countably many memories, $\sigma$ an $(m_t)$-based strategy of Player 1 and $z_1$ an initial state. Let $\tau^1,\dots,\tau^k$ ($k\ge1$) be pure $(m_t)$-based strategies of Player 2, $\tau^i$ playing the action $\tau^i(t,z_t,m_t)$ at stage $t$. Then there is a behavioral strategy $\tau$ of Player 2, which may use the whole public history, such that for every $n$
--   $$\gamma_n(\sigma,\tau)=\frac1k\sum_{i=1}^k\gamma_n(\sigma,\tau^i).$$
--
--   This is Kuhn's theorem in the form needed for Theorem 2: the uniform mixture of the $\tau^i$ is realized by playing, at each stage, the action of a uniformly chosen index among those consistent with Player 2's own past actions.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 5, proof of Theorem 2, p. 19 (PDF 20): the uniform mixture $\tau$ of $\tau^i$, $i\in X$, with $\gamma_n(\sigma,\tau)=\frac1{|X|}\sum_i\gamma_n(\sigma,\tau^i)$

import Mathlib
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- Kuhn's theorem for uniform mixtures of pure `(m_t)`-based strategies of Player 2: for pure
strategies `τ^1, …, τ^k` (`k ≥ 1`), with `τ^i` playing `τ^i(t, z_t, m_t)`, there is a behavioral
strategy `τ` of Player 2 whose expected average payoffs are the averages
`γ_n(σ, τ) = (1/k) Σ_i γ_n(σ, τ^i)` for every `n`. -/
theorem pure_mixture_gamma
    {Z I J Mem : Type*} [Fintype Z] [Fintype I] [Fintype J] [Countable Mem]
    (Γ : StochasticGame Z I J) (m₁ : Mem) (σm : MemoryProcess Z I J Mem)
    (σα : MemStrategy Z I Mem) (z₁ : Z) (k : ℕ) (hk : 0 < k) (τs : Fin k → ℕ → Z → Mem → J) :
    ∃ τ : P2Strategy Z Mem I J, ∀ n : ℕ,
      gammaN Γ (Γ.strictPlayMeasure m₁ σm σα τ z₁) n =
        (1 / (k : ℝ)) * ∑ i, gammaN Γ (Γ.strictPlayMeasure m₁ σm σα
          (fun h => PMF.pure (τs i (h.1.length + 1) h.2.1 h.2.2)) z₁) n := by sorry

end StochGameMemory
