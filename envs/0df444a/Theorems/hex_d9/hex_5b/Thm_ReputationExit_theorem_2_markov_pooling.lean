-- Prove2me | Theorems.hex_d9.hex_5b.Thm_ReputationExit_theorem_2_markov_pooling
-- name    : ReputationExit.theorem_2_markov_pooling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:33:28.012492+00:00
-- url     : https://prove2.me/theorems/d95bac05-b9bf-5236-be55-d90ca4339697
-- title:
--   Theorem 2(1): Markov equilibria pool on $c^*$
-- statement:
--   This is the equilibrium-selection half of the first statement of Theorem 2: for a precise enough prior and precise enough signals, **every Markov equilibrium pools on the Stackelberg posture $c^*$**, and its payoffs are exactly the repeated static values at $c^*$.
--
--   **Setting.** Work in the regime-change game of Section 5 with cost function $\kappa$ on $[0,\bar c]$ (continuous, strictly increasing, $\kappa(0)=0$, $\kappa(\bar c)>1$), noise density $q$, prior mean $\mu$, and a family of prior densities $P_\tau$ indexed by their variance $\tau$. Fix $c^*\neq 0$. For $\tau$ and $\varsigma$ let $G$ be the game with prior $P_\tau$, and assume
--
--   1. Assumption 3 holds at noise level $\varsigma$, $(\theta-\mu)^2P_\tau(\theta)$ is integrable and $\operatorname{var}(\theta)=\tau$;
--   2. $c^*\in c^*(0)$, the set of limits of optimal commitment postures as $\varsigma\to 0$.
--
--   Let $\Omega=\{\omega_R,\omega_{c^*}\}$, so the regime chooses between the static Nash posture $0$ and $c^*$, and write $N(c)$ for the Nash correspondence of the dissidents' game and $f(\alpha)$ for the survival probability under the attack profile $\alpha$.
--
--   **Statement.** There are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to 0$ as $\tau\downarrow 0$ such that, whenever $0<\tau<\bar\tau$, $0<\varsigma<\bar\varsigma(\tau)$, the prior commitment probability is $p_0\in(0,1)$ and $\frac{1}{1+c^*}<\mu$:
--
--   1. a Markov equilibrium (with $\delta=1$) exists;
--   2. the set of Markov equilibrium payoffs equals
--   $$\Big\{\ \frac{f(\alpha)\,(1-\kappa(c^*))}{1-f(\alpha)}\ :\ \alpha\in N(c^*)\Big\},$$
--   the set of values of repeating a static Nash reply to $c^*$;
--   3. the upper Stackelberg payoff is attained at $c^*$: $V^*=\max_{\alpha\in N(c^*)}\frac{f(\alpha)(1-\kappa(c^*))}{1-f(\alpha)}$.
--
--   In particular $\underline U^M=\min_{\alpha\in N(c^*)} f(\alpha)(1-\kappa(c^*))/(1-f(\alpha))$, so the first statement of Theorem 2 ($\underline U^M=V^*$) reduces to the dissidents' game at $c^*$ having a single equilibrium survival value.
--
--   This is the "$c^*$-incentive compatibility $\Rightarrow$ the regime sustains $c^*$ in every Markov equilibrium" step of the proof of Theorem 2 (via Theorem 1), made quantitative: by Chebyshev's inequality the survival probability of every Nash reply to a posture near $c^*$ exceeds $1-(1-\kappa(c^*))/4$, while at posture $0$ all dissidents attack and survival is $P_\theta(\theta\ge 1)\le 1/2$.
--
--   **Formalization Note.** The environment is `G.toEnv ς {0, cstar}`; Markov equilibria are `IsMarkovPerfect cs 1 p0`, payoffs `markovPayoffs`, and the repeated value is `repeatedValue 1 r cs`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 2 (first statement), p. 22; proof p. 36 ("Pθ(c*) = 1−Pθ(θ*(c*)) > 1−Pθ(µ−η) ≥ 1− τ/η² ... Pθ(0)→0 ... the incentive constraint holds. Theorem 1 implies the regime can sustain c* and some best response to c* in the unique Markov equilibrium")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_markov_pooling (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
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
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.markovPayoffs cs 1 p0 =
              (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) ∧
            E.upperStackelberg 1 = E.upperResp 1 cs) := by sorry
