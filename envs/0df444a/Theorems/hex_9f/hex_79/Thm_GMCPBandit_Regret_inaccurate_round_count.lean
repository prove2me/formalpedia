-- Prove2me | Theorems.hex_9f.hex_79.Thm_GMCPBandit_Regret_inaccurate_round_count
-- name    : GMCPBandit.Regret.inaccurate_round_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:25:32.541651+00:00
-- url     : https://prove2.me/theorems/9f79ee62-173b-5e15-83fa-79e91a79122b
-- title:
--   Markov bound on the number of rounds with an inaccurate random-sample prediction at the current covariate
-- statement:
--   Consider the G-MCP-Bandit model of §3 with covariates $X_t\sim\mathcal P_x$ concentrated on $\mathcal X\subseteq\{\|x\|_\infty\le x_{\max}\}$, rewards in $[-R_{\max},R_{\max}]$ with densities $g(\cdot\mid x^\top\beta_k)$, $\|\beta_k\|_1\le b$, and $|f'(r\mid\eta)|\le\sigma$ for $|\eta|\le bx_{\max}$. Let $|\mathcal K|\ge2$ and $\delta>0$.
--
--   Then there are constants $C_0^*$ and $C_5^*>0$ such that, for $C_0\ge\max\{20,C_0^*\}$, $t_0=2C_0|\mathcal K|$, $0<C_5\le C_5^*$, every 2sWL selection rule and every $a>0$, the following holds for every horizon $t$ and every $c>0$. Let $N_t$ be the number of rounds $1\le s\le t$ such that, for some decision $j$,
--   $$
--   \big|\mu\big(X_s^\top\beta^{\rm random}_j(s-1)\big)-\mu\big(X_s^\top\beta_j\big)\big|>\delta .
--   $$
--   Then
--   $$
--   \mathbb P(N_t\ge c)\ \le\ \frac{e^2t_0^2+4|\mathcal K|}{c}.
--   $$
--
--   The random-sample estimates $\beta^{\rm random}_j(s-1)$ are those used by the first level of the algorithm in round $s$. With $\delta=h/4$, `arm_eq_of_accurate` shows that in every other round outside forced exploration, a covariate of $U_k$ is assigned to $k$. So $N_t$, together with the number of exploration rounds, bounds the "bad rounds" of the whole-sample analysis. Taking $c=\varepsilon t$, the bad rounds form a fraction at most $\varepsilon$ of all rounds except with probability $O(1/t)$.
--
--   **Formalization Note** The bound is Markov's inequality, $\mathbb P(N_t\ge c)\le\mathbb E N_t/c$. By `random_accuracy_next`, the probability that round $s$ is counted is at most $2|\mathcal K|/s^2$ once $\log s\ge2(1+\log t_0)$, i.e. $s\ge e^2t_0^2$, and at most $1$ before. Since $\sum_{s\ge1}s^{-2}\le2$, this gives $\mathbb EN_t\le e^2t_0^2+4|\mathcal K|$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 18, event E₆ (8) and Proposition 4; p. ec5, proof of Proposition 6; pp. 15, ec5–ec7, proof of Theorem 1

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

open Classical in
/-- **The number of rounds whose first-level predictions are inaccurate is bounded in expectation**
(the rounds outside `E₆` in the proofs of Proposition 6 and Theorem 1). With the constants of
`random_accuracy_next`, the expected number of rounds `s ≤ t` in which some random-sample estimate
`β^random_j(s−1)` predicts the expected reward at `X_s` with error larger than `δ` is at most
`e²t₀² + 4|𝒦|`, uniformly in `t`; hence this number is at least `c` with probability at most
`(e²t₀² + 4|𝒦|)/c`. -/
theorem inaccurate_round_count {d K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (hPX : PX 𝒳ᶜ = 0)
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax b Rmax σ : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hxmax : 0 ≤ xmax) (hb : 0 < b)
    (h𝒳 : ∀ x ∈ 𝒳, ∀ j, |x j| ≤ xmax) (hβ : ∀ k, l1 (β k) ≤ b)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C0min C5max : ℝ, 0 < C5max ∧ ∀ C0 : ℝ, max 20 C0min ≤ C0 →
    ∀ C5 : ℝ, 0 < C5 → C5 ≤ C5max →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel → ∀ a : ℝ, 0 < a →
    ∀ t : ℕ, ∀ c : ℝ, 0 < c →
      P.real {ω | c ≤ (((Finset.Icc 1 t).filter (fun s => ∃ j : Fin K,
        δ < |meanFn ν g (X s ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j (s - 1) ω) -
          meanFn ν g (X s ω ⬝ᵥ β j)|)).card : ℝ)} ≤
        (Real.exp 2 * (2 * C0 * K) ^ 2 + 4 * K) / c := by sorry

end GMCPBandit.Regret
