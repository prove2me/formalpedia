-- Prove2me | Theorems.hex_57.hex_f9.Thm_StochGameMemory_lemma_4_value_and_boundary_terms
-- name    : StochGameMemory.lemma_4_value_and_boundary_terms
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:28.273276+00:00
-- url     : https://prove2.me/theorems/57f9b5f0-f853-59d7-8416-cc7d0f821d4f
-- title:
--   Lemma 4 — inequalities (23) and (24) for σ_{ε,M,λ} beyond the threshold max(M₁, M₂, M₃, M₄)
-- statement:
--   **Lemma 4** (p. 15, PDF 16). Let $0\le r\le1$, $0<\varepsilon<1/4$, $\gamma=1+\varepsilon/9$ and $\lambda(s)=1/(s\ln^2s)$. There is a threshold $M_0$ (the paper's $\max(M_1,M_2,M_3,M_4)$) such that for every $M>M_0$, every selection $x$ of stationary strategies with $x(\lambda)$ optimal in the $\lambda$-discounted game for each $\lambda\in(0,1)$, the strategy $\sigma=\sigma_{\varepsilon,M,\lambda}$, every $(\overline m_t)$-based strategy $\tau$ of Player 2, every initial state $z_1$ and every $n\ge1$:
--   $$E\,\frac1n\sum_{i=1}^nv_{\lambda_{i+1}}(z_{i+1})\ge v(z_1)-\varepsilon/8,\tag{23}$$
--   $$-E\,\frac1n\sum_{i=1}^n1_{\{s_i=M\}}\ge-\frac9{n\varepsilon\lambda(M)},\qquad\text{and}\qquad-\frac9{n\varepsilon\lambda(M)}\ge-\frac\varepsilon8\ \text{ whenever } n\ge\frac{72}{\varepsilon^2\lambda(M)}.\tag{24}$$
--
--   Differences from the source:
--   - reading: M > max(M_1, M_2, M_3, M_4) → ∃ M₀, ∀ M > M₀; reason: M_1, …, M_4 are existence constants (Lemma 3 and (13)-(15)), so the threshold is existential
--   - reading: σ plays at stage i an optimal strategy of the λ_i-discounted game → any selection x : ℝ → Z → Δ(I) with IsDiscOptimalStationary Γ λ (x λ) for every λ ∈ (0, 1); reason: a stationary strategy is optimal in the discounted game iff it is optimal in every local game with continuation v_λ (Shapley); this is property (20), the only one the proof uses; the paper fixes an arbitrary choice
--   - generalization: (24): −E(1/n)Σ 1{s_i = M} ≥ −9/(nελ(M)) ≥ −ε/8 ∀ n ≥ 72/(ε²λ(M)) → first inequality for every n ≥ 1; second for n ≥ 72/(ε²λ(M)); reason: the proof ((31), PDF 17) gives the first inequality for every n; restricting n gives the printed chain
--   - reading: P_{σ,τ} from the game's initial state (not named in the lemma) → ∀ z₁; reason: the lemma holds for every initial state; the proof never uses z₁
--   - encoding: E (1/n) Σ … → n ≥ 1; reason: 1/n needs n ≥ 1
--   - encoding: memory law of σ_{ε,M,λ} (PDF 11) → sec4Update with probabilities clipped into [0, 1]; reason: M₀ may be taken ≥ 9(1 + ε/2)/ε, where M(γ − 1) ≥ 1 + ε/2 and the clipping is inactive (StochGameMemory_sanity), so the statement is the printed one
--   - reading: v_λ, the value of the λ-discounted game (Shapley [29]) → discValue: the fixed point of the Shapley operator (local matrix-game values, published IsMatVal); reason: Shapley [29], the paper's citation for v_λ: for 0 < λ ≤ 1 the value is the unique fixed point (published shapley_fixed_point)
--   - encoding: v(z) = lim_{λ→0+} v_λ(z) → limUnder (𝓝[>] 0) (fun λ => v_λ z); reason: the limit exists by Bewley-Kohlberg [4], so limUnder is that limit
--   - encoding: P_{σ,τ} on plays and memory sequences → Ionescu-Tulcea trajectory measure (Kernel.trajMeasure) on ℕ → Z × Mem × I × J, coordinate t−1 holding stage t; reason: same law: actions drawn independently given the public history, then z_{t+1} ~ p, then m_{t+1} ~ σ_m
--   - encoding: finite state and action sets Z, I, J → Fintype with Nonempty Z, I, J; reason: a game has a state and actions for both players; mixed actions in Δ(I) exist only for nonempty I
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Lemma 4, p. 15 (PDF 16)

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- **Lemma 4** (arXiv:2505.02623v1, p. 15, PDF 16). Let `0 ≤ r ≤ 1`, `0 < ε < 1/4`, `γ = 1 + ε/9`
and `λ(s) = 1/(s ln² s)`. There is a threshold `M₀` (the paper's `max(M₁, M₂, M₃, M₄)`) such that
for every `M > M₀`, every selection `x` of stationary strategies with `x(λ)` optimal in the
`λ`-discounted game for every `λ ∈ (0, 1)`, the strategy `σ = σ_{ε,M,λ}`, every
`(m̄_t)`-based strategy `τ` of Player 2, every initial state `z₁` and every `n ≥ 1`:
(23) `E (1/n) Σ_{i=1}^n v_{λ_{i+1}}(z_{i+1}) ≥ v(z₁) − ε/8`, and
(24) `−E (1/n) Σ_{i=1}^n 1{s_i = M} ≥ −9/(nελ(M))`, and `−9/(nελ(M)) ≥ −ε/8` whenever
`n ≥ 72/(ε²λ(M))`. -/
theorem lemma_4_value_and_boundary_terms
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ < M →
      ∀ (x : ℝ → Z → PMF I), (∀ lam : ℝ, 0 < lam → lam < 1 → Γ.IsDiscOptimalStationary lam (x lam)) →
      ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z) (n : ℕ), 1 ≤ n →
        -- (23)
        Γ.limValue z₁ - ε / 8 ≤
            ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
                Γ.discValue (lamLog (sOf ε M (memAt ω (i + 1)))) (stateAt ω (i + 1))
              ∂(Γ.sec4Measure ε M lamLog (StochasticGame.sec4Act ε M lamLog x) τ z₁) ∧
        -- (24), first inequality
        -9 / (n * ε * lamLog M) ≤
            -∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
                (if sOf ε M (memAt ω i) = M then (1 : ℝ) else 0)
              ∂(Γ.sec4Measure ε M lamLog (StochasticGame.sec4Act ε M lamLog x) τ z₁) ∧
        -- (24), second inequality
        (72 / (ε ^ 2 * lamLog M) ≤ n → -(ε / 8) ≤ -9 / (n * ε * lamLog M)) := by sorry

end StochGameMemory
