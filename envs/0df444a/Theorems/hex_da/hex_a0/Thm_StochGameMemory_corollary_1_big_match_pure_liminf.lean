-- Prove2me | Theorems.hex_da.hex_a0.Thm_StochGameMemory_corollary_1_big_match_pure_liminf
-- name    : StochGameMemory.corollary_1_big_match_pure_liminf
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:47.636544+00:00
-- url     : https://prove2.me/theorems/daa0677f-0ba5-5998-8ca1-0b7b832f6184
-- title:
--   Corollary 1 (Section 5, Big Match) — some pure (m_t)-based strategy of Player 2 holds lim inf γ_n ≤ δ
-- statement:
--   **Corollary 1 (Section 5, Big Match)** (p. 17, PDF 18). In the Big Match, for every positive integer $M$, every memory process $(m_t)$ in $\mathcal M_M$, every $\delta>0$ and every $(m_t)$-based strategy $\sigma$ of Player 1, there is a pure $(m_t)$-based strategy $\tau$ of Player 2 such that
--   $$\liminf_{n\to\infty}\gamma_n(\sigma,\tau)\le\delta.\tag{33}$$
--
--   Differences from the source:
--   - encoding: lim inf_{n→∞} γ_n ≤ δ → liminf in EReal of the real sequence; reason: γ_n ∈ [0, 1], so this is the real lim inf; EReal avoids any junk value
--   - reading: memory process (m_t) in 𝓜_M (never defined) → MemoryProcess with memories in Fin M and time-dependent updating σ_m(t, m_t, i_t, j_t, z_{t+1}); reason: the proof of Lemma 5 (PDF 19) uses memories in [M] = {1, …, M}; the section title allows a clock
--   - generalization: m_1 = 0 (w.l.o.g.) → any initial memory m₁ : Fin M; reason: m₁ = the first memory state gives the printed claim
--   - encoding: positive integer M → M : ℕ with m₁ : Fin M; reason: Fin M is nonempty exactly when M ≥ 1
--   - encoding: (m_t)-based strategy σ of Player 1 → MemStrategy: σ_α(t, z_t, m_t), time-dependent allowed; reason: the definition on PDF 8
--   - encoding: pure (m_t)-based strategy N × [M] → {0, 1} → PureMemStrategy M = ℕ → BMState → Fin M → Fin 2, played as a Dirac strategy on public histories; reason: actions in the absorbing states do not matter; in z₀ it is the paper's map
--   - encoding: the Big Match → bigMatch : StochasticGame BMState BMAct (Fin 2), play from z₀ = live; reason: the same game as an instance of the general game, so γ_n is the same object
--   - encoding: P_{σ,τ} on plays and memory sequences → Ionescu-Tulcea trajectory measure (Kernel.trajMeasure) on ℕ → Z × Mem × I × J, coordinate t−1 holding stage t; reason: same law: actions drawn independently given the public history, then z_{t+1} ~ p, then m_{t+1} ~ σ_m
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Corollary 1 (Section 5, Big Match), p. 17 (PDF 18)

import Mathlib
import Definitions.hex_76.hex_91.Def_StochGameMemory_BigMatch

open MeasureTheory ProbabilityTheory Filter

namespace StochGameMemory

/-- **Corollary 1 (Section 5, Big Match)** (arXiv:2505.02623v1, p. 17, PDF 18). In the Big Match,
for every positive integer `M`, every memory process in `𝓜_M` (memories in `Fin M`,
time-dependent updating allowed, initial memory `m₁`; `m₁ : Fin M` forces `M ≥ 1`), every
`δ > 0` and every `(m_t)`-based
strategy `σ` of Player 1, there is a pure `(m_t)`-based strategy `τ` of Player 2 with
`liminf_n γ_n(σ, τ) ≤ δ` (33). -/
theorem corollary_1_big_match_pure_liminf
    (M : ℕ) (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (δ : ℝ) (hδ : 0 < δ) (σα : MemStrategy BMState BMAct (Fin M)) :
    ∃ τ : PureMemStrategy M,
      liminf (fun n : ℕ => ((bmGamma m₁ σm σα τ.toP2 n : ℝ) : EReal)) atTop ≤ (δ : EReal) := by sorry

end StochGameMemory
