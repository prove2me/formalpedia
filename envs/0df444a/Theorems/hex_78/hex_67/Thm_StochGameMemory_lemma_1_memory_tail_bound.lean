-- Prove2me | Theorems.hex_78.hex_67.Thm_StochGameMemory_lemma_1_memory_tail_bound
-- name    : StochGameMemory.lemma_1_memory_tail_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:24.590762+00:00
-- url     : https://prove2.me/theorems/7867dcb3-6db7-55f9-84c3-e79cb7ca4a3d
-- title:
--   Lemma 1 — the memory of σ_{ε,M,λ} exceeds K_ε ln n by stage n with probability at most 1/n² (corrected: the printed memory law is a probability law)
-- statement:
--   **Lemma 1** (p. 11, PDF 12). Let $0\le r\le1$, $\varepsilon\in(0,1)$, $\gamma=1+\varepsilon/9$, a discount-rate function $\lambda:(1,\infty)\to(0,1)$ and $M>2$ such that the printed memory law of $\sigma_{\varepsilon,M,\lambda}$ (PDF 11) is a probability law, i.e. its up- and down-probabilities lie in $[0,1]$ (this holds e.g. whenever $M(\gamma-1)\ge1+\varepsilon/2$). Let $K_\varepsilon\ge4/\ln\gamma$. Under the memory law of $\sigma_{\varepsilon,M,\lambda}$ with any time-independent action rule of Player 1, for every $(\overline m_i)$-based strategy $\tau$ of Player 2, every initial state and all integers $n\ge M$,
--   $$P_{\sigma,\tau}\Big(\max_{i\le n}m_i\ge K_\varepsilon\ln n\Big)\le\frac1{n^2}.$$
--
--   Differences from the source:
--   - correction: σ_{ε,M,λ} for every M > 2 (Lemma 1: "for all integers n ≥ M > 2") → M > 2 and the premise Sec4LawIsProb: the printed up/down probabilities of the memory law lie in [0, 1] for every memory, state, action pair and next state; reason: the memory law on PDF 11 is a probability only if d_i/(s_i(γ−1)) ≤ 1; with x_i = 1, v_{λ_i}(z_{i+1}) = 0, s_i = M it equals (1 + ε/2)/(M(γ−1)) > 1 for M < 9(1 + ε/2)/ε (e.g. ε = 1/2, M = 3), so σ_{ε,M,λ} does not exist there; excluded cases: exactly the (Γ, ε, M, λ) for which the printed law is not a probability distribution (the premise holds whenever M(γ − 1) ≥ 1 + ε/2)
--   - generalization: σ plays at stage i an optimal strategy of the λ_i-discounted game → any time-independent action rule act : Z → ℕ → Δ(I); reason: the proof (PDF 12-13) uses only the memory law; act = sec4Act gives the printed lemma
--   - generalization: C/ln γ ≥ K_ε ≥ 4/ln γ → K ≥ 4/ln γ; reason: the upper bound plays no role in the lemma; every printed K_ε satisfies the premise
--   - encoding: λ : (1, ∞) → (0, 1) → lamf : ℝ → ℝ with 0 < lamf s < 1 for every s > 1; reason: only values at s_i ≥ M > 1 are used
--   - reading: P_{σ,τ} from the game's initial state (not named in the lemma) → ∀ z₁; reason: the lemma holds for every initial state; the proof never uses z₁
--   - encoding: memory law of σ_{ε,M,λ} (PDF 11) → sec4Update: the printed up/down probabilities clipped into [0, 1]; reason: under the premise Sec4LawIsProb both printed probabilities lie in [0, 1], so the clipping is inactive and the law is the printed one
--   - reading: v_λ, the value of the λ-discounted game (Shapley [29]) → discValue: the fixed point of the Shapley operator (local matrix-game values, published IsMatVal); reason: Shapley [29], the paper's citation for v_λ: for 0 < λ ≤ 1 the value is the unique fixed point (published shapley_fixed_point)
--   - encoding: P_{σ,τ} on plays and memory sequences → Ionescu-Tulcea trajectory measure (Kernel.trajMeasure) on ℕ → Z × Mem × I × J, coordinate t−1 holding stage t; reason: same law: actions drawn independently given the public history, then z_{t+1} ~ p, then m_{t+1} ~ σ_m
--   - encoding: finite state and action sets Z, I, J → Fintype with Nonempty Z, I, J; reason: a game has a state and actions for both players; mixed actions in Δ(I) exist only for nonempty I
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Lemma 1, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML

open MeasureTheory ProbabilityTheory Filter

namespace StochGameMemory

/-- **Lemma 1** (arXiv:2505.02623v1, p. 11, PDF 12). Let `0 ≤ r ≤ 1`, `ε ∈ (0, 1)`, `M > 2`
(`γ = 1 + ε/9`), a discount-rate function `λ : (1, ∞) → (0, 1)` such that the printed memory law of
`σ_{ε,M,λ}` is a probability law (`Sec4LawIsProb`; e.g. whenever `M(γ − 1) ≥ 1 + ε/2`), any
time-independent action rule of Player 1 and any `K_ε ≥ 4/ln γ`. For the memory law of
`σ_{ε,M,λ}`, every `(m̄_i)`-based strategy `τ` of Player 2, every initial state and all integers
`n ≥ M`: `P_{σ,τ}(max_{i ≤ n} m_i ≥ K_ε ln n) ≤ 1/n²`. -/
theorem lemma_1_memory_tail_bound
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (ε M : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : 2 < M) (lamf : ℝ → ℝ) (hlam : ∀ s, 1 < s → 0 < lamf s ∧ lamf s < 1)
    (hlaw : Γ.Sec4LawIsProb ε M lamf)
    (act : StationaryMemStrategy Z I ℕ) (K : ℝ) (hK : 4 / Real.log (gammaEps ε) ≤ K)
    (τ : P2Strategy Z ℕ I J) (z₁ : Z) (n : ℕ) (hn : M ≤ n) :
    Γ.sec4Measure ε M lamf act τ z₁ {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by sorry

end StochGameMemory
