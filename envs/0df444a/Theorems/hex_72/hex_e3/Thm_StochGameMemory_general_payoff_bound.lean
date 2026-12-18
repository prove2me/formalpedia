-- Prove2me | Theorems.hex_72.hex_e3.Thm_StochGameMemory_general_payoff_bound
-- name    : StochGameMemory.general_payoff_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:21:52.341775+00:00
-- url     : https://prove2.me/theorems/72e350b8-92c0-58dd-a2fb-c470f451ac9c
-- title:
--   Payoff analysis of $\sigma_{\varepsilon,M,\lambda}$: inequalities (22)-(24)
-- statement:
--   Let $\Gamma$ be a finite stochastic game with payoffs in $[0,1]$, so that $0\le v_\lambda\le1$, and let $0<\varepsilon<1/4$, $\gamma=1+\varepsilon/9$, $\lambda(s)=1/(s\ln^2s)$. There is $M_0>0$, depending only on $\varepsilon$, such that the following holds for every $M\ge M_0$. Assume that
--
--   1. adjacent memory levels $s_k=\gamma^kM$ satisfy $|v_{\lambda(s_k)}-v_{\lambda(s_{k+1})}|\le\varepsilon(\gamma-1)/(32\ln^2s_{k+1})$;
--   2. $V:Z\to[0,\infty)$ satisfies $V(z)-\varepsilon/8\le v_{\lambda(M)}(z)-1/\ln M$;
--   3. $x(\lambda)$ is an optimal stationary strategy of the $\lambda$-discounted game for every $\lambda\in(0,1)$.
--
--   Run the encoded memory law of $\sigma_{\varepsilon,M,\lambda}$ (`encUpdate`, `encAct`) whose payoff estimate $\hat x\in[0,1]$ equals the stage payoff at every memory $\mathrm{enc}(k,z)$ storing the current state and dominates it at the initial memory, of level $0$. Then for every strategy $\tau$ of Player 2, every initial state $z_1$ and every $n\ge1$, with $s_i=\gamma^{\kappa(m_i)}M$ and $\lambda_i=\lambda(s_i)$,
--   $$E\frac1n\sum_{i=1}^nv_{\lambda_{i+1}}(z_{i+1})\ge V(z_1)-\frac\varepsilon8,\qquad E\frac1n\sum_{i=1}^n\mathbf 1_{\{s_i=M\}}\le\frac9{n\varepsilon\lambda(M)},$$
--   $$\gamma_n\ge E\frac1n\sum_{i=1}^nv_{\lambda_{i+1}}(z_{i+1})-\frac{9\varepsilon}{16}-E\frac1n\sum_{i=1}^n\mathbf 1_{\{s_i=M\}} .$$
--
--   These are inequalities (23), (24) and (22) of the paper; together they give the uniform $\varepsilon$-optimality (3).
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, pp. 14-16 (PDF 15-17), inequalities (17)-(22) and Lemma 4 with its proof

import Mathlib
import Definitions.hex_cb.hex_6e.Def_StochGameMemory_GenUpdate

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- The payoff analysis of §4 (pp. 13-16, PDF 14-17: inequalities (17)-(22) and Lemma 4) for the
encoded memory law `encUpdate` of `σ_{ε,M,λ}`, `λ(s) = 1/(s ln² s)`, under the two value
properties (13), (21) of `s ↦ v_{λ(s)}` (here with a reference vector `V` in place of `v`).
The drift estimate `x̂` equals the stage payoff at every memory `enc k z` storing the current
state, and dominates it at the initial memory (level `0`). For `M` beyond a threshold depending
only on `ε`, every strategy `τ` of Player 2, initial state `z₁` and `n ≥ 1`:
(23) `E (1/n) Σ_{i ≤ n} v_{λ_{i+1}}(z_{i+1}) ≥ V(z₁) − ε/8`;
(24) `E (1/n) Σ_{i ≤ n} 1{s_i = M} ≤ 9/(n ε λ(M))`;
(22) `γ_n ≥ E (1/n) Σ v_{λ_{i+1}}(z_{i+1}) − 9ε/16 − E (1/n) Σ 1{s_i = M}`. -/
theorem general_payoff_bound
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (hv01 : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z, 0 ≤ Γ.discValue lam z ∧ Γ.discValue lam z ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      (∀ (k : ℕ) (z : Z),
        |Γ.discValue (lamLog (sOf ε M k)) z - Γ.discValue (lamLog (sOf ε M (k + 1))) z| ≤
          ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)) →
      ∀ V : Z → ℝ, (∀ z, 0 ≤ V z) →
      (∀ z, V z - ε / 8 ≤ Γ.discValue (lamLog M) z - 1 / Real.log M) →
      ∀ x : ℝ → Z → PMF I, (∀ lam : ℝ, 0 < lam → lam < 1 → Γ.IsDiscOptimalStationary lam (x lam)) →
      ∀ (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ) (m₁ : ℕ),
      (∀ k z, κ (enc k z) = k) → κ m₁ = 0 →
      (∀ z m a b, 0 ≤ xhat z m a b ∧ xhat z m a b ≤ 1) →
      (∀ k z a b, xhat z (enc k z) a b = Γ.r z a b) →
      (∀ z a b, Γ.r z a b ≤ xhat z m₁ a b) →
      ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z) (P : Measure (Play Z ℕ I J)),
      P = Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
            (StochasticGame.encAct ε M lamLog κ x) τ z₁ →
      ∀ n : ℕ, 1 ≤ n →
        V z₁ - ε / 8 ≤
            ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
              Γ.discValue (lamLog (sOf ε M (κ (memAt ω (i + 1))))) (stateAt ω (i + 1)) ∂P ∧
        ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, (if κ (memAt ω i) = 0 then (1 : ℝ) else 0) ∂P ≤
            9 / (n * ε * lamLog M) ∧
        (∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
              Γ.discValue (lamLog (sOf ε M (κ (memAt ω (i + 1))))) (stateAt ω (i + 1)) ∂P)
            - 9 * ε / 16
            - ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, (if κ (memAt ω i) = 0 then (1 : ℝ) else 0) ∂P
          ≤ gammaN Γ P n := by sorry

end StochGameMemory
