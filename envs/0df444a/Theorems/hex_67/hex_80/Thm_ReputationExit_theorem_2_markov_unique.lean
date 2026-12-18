-- Prove2me | Theorems.hex_67.hex_80.Thm_ReputationExit_theorem_2_markov_unique
-- name    : ReputationExit.theorem_2_markov_unique
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T10:33:34.419335+00:00
-- url     : https://prove2.me/theorems/67802bac-0139-5ca2-9a49-183964946f14
-- title:
--   Theorem 2(1): unique equilibrium value at $c^*$
-- statement:
--   This is the equilibrium-uniqueness input to the first statement of Theorem 2: for a precise enough prior and precise enough signals, **all Nash equilibria of the dissidents' game at the Stackelberg posture $c^*$ give the regime the same repeated value**.
--
--   **Setting.** Work in the regime-change game of Section 5 with cost function $\kappa$ on $[0,\bar c]$ (continuous, strictly increasing, $\kappa(0)=0$, $\kappa(\bar c)>1$), noise density $q$, prior mean $\mu$, and a family of prior densities $P_\tau$ indexed by their variance $\tau$. Fix $c^*\neq 0$. For $\tau$ and $\varsigma$ let $G$ be the game with prior $P_\tau$, and assume
--
--   1. Assumption 3 holds at noise level $\varsigma$, $(\theta-\mu)^2P_\tau(\theta)$ is integrable and $\operatorname{var}(\theta)=\tau$;
--   2. $c^*\in c^*(0)$.
--
--   Let $\Omega=\{\omega_R,\omega_{c^*}\}$, write $N(c^*)$ for the Nash correspondence of the dissidents' game at posture $c^*$ and $f(\alpha)$ for the survival probability under $\alpha$.
--
--   **Statement.** There are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\downarrow0$ such that, whenever $0<\tau<\bar\tau$, $0<\varsigma<\bar\varsigma(\tau)$ and $\frac1{1+c^*}<\mu$,
--   $$\min_{\alpha\in N(c^*)}\frac{f(\alpha)(1-\kappa(c^*))}{1-f(\alpha)}=\max_{\alpha\in N(c^*)}\frac{f(\alpha)(1-\kappa(c^*))}{1-f(\alpha)} .$$
--
--   In the paper this follows from Proposition 5 ("$N(c)$ is single-valued" for $\varsigma$ small, p. 21): the cutoff strategy is the essentially unique strategy surviving iterated deletion of strictly dominated strategies, so every Nash equilibrium yields the same survival probability. Combined with the pooling result for Markov equilibria it gives $\underline U^M=V^*$.
--
--   **Formalization Note.** `lowerResp 1 cs` and `upperResp 1 cs` are the infimum and supremum of `repeatedValue 1 r cs` over `r ∈ N(c*)`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5 (pp. 20-21: "Proposition 5 implies not only that N(c) is single-valued ...") as used in the proof of Theorem 2, first statement (p. 36: "UM = V*")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_markov_unique (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        (1 / (1 + cstar) < mu → E.lowerResp 1 cs = E.upperResp 1 cs) := by sorry
