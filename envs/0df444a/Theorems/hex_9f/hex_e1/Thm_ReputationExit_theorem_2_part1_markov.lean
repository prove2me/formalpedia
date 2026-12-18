-- Prove2me | Theorems.hex_9f.hex_e1.Thm_ReputationExit_theorem_2_part1_markov
-- name    : ReputationExit.theorem_2_part1_markov
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T10:03:31.128486+00:00
-- url     : https://prove2.me/theorems/9fe11427-af20-5e94-b303-1fa236c62d8b
-- title:
--   Theorem 2(1), Markov clause: if $\frac1{1+c^*}<\mu$, Markov equilibria exist and $\underline U^M=V^*$
-- statement:
--   This is the **Markov clause of the first statement of Theorem 2** (risk-dominant threshold below the mean strength: in Markov equilibrium the regime attains its upper Stackelberg payoff).
--
--   Fix the cost $\kappa$ (continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$), the noise density $q$, the mean strength $\mu$, a commitment action $c^*\neq0$ and a family $P_\tau$ of strength densities indexed by $\tau$. For every $\eta>0$ there are $\bar\tau>0$ and a function $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\downarrow0$ such that the following holds. Let $\tau\in(0,\bar\tau)$ and let $\varsigma$ be a noise level with
--
--   1. Assumption 3 for $(q,P_\tau,\varsigma)$, $\operatorname{var}_{P_\tau}(\theta)=\tau$ (with $(\theta-\mu)^2P_\tau(\theta)$ integrable),
--   2. $0<\varsigma<\bar\varsigma(\tau)$, and $c^*\in c^*(0)$.
--
--   Consider the reputation game with long-run actions $C=\{0,c^*\}$, types $\{\omega_R,\omega_{c^*}\}$ and any prior $\mu_0(\omega_R)=p_0\in(0,1)$, with discount factor $\delta=1$. If
--
--   $$
--   \frac{1}{1+c^*}<\mu,
--   $$
--
--   then Markov perfect equilibria exist and the rational regime's lowest Markov equilibrium payoff equals the upper Stackelberg payoff:
--
--   $$
--   \underline U^M=V^*,\qquad V^*=\max_{c\in C}\ \sup_{\alpha\in N(c)}\frac{f(\alpha)\,(1-\kappa(c))}{1-f(\alpha)} .
--   $$
--
--   Together with the survival clause ($f(a^*(c^*))>1-\eta$ for every $a^*(c^*)\in N(c^*)$), this is the first statement of Theorem 2. In the source it follows from Theorem 1 (uniqueness of the Markov equilibrium under $c^*$-incentive compatibility), once the survival estimate shows that the incentive constraint $P_\theta(c^*)-P_\theta(0)\ge\kappa(c^*)[1-P_\theta(0)]$ holds for small $\tau$.
--
--   **Formalization Note** The hypotheses, quantifier order and encodings are exactly those of the platform statement of Theorem 2 (theorem_2), restricted to the clause "Markov payoffs are nonempty and $\underline U^M=V^*$" of its first conclusion. The variable $\eta$ is kept so that the quantifier structure matches theorem_2 verbatim.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 2 (first statement), p. 22; proof p. 36 ("incentive compatibility is equivalent to Pθ(c*)−Pθ(0) ≥ κ(c*)[1−Pθ(0)] ... Theorem 1 implies the regime can sustain c* ... in the unique Markov equilibrium")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_part1_markov (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > (0 : ℝ), ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧ E.lowerMarkov cs 1 p0 = E.upperStackelberg 1) := by sorry
