-- Prove2me | Theorems.hex_ac.hex_08.Thm_ReputationExit_theorem_2_part2
-- name    : ReputationExit.theorem_2_part2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:53:53.858352+00:00
-- url     : https://prove2.me/theorems/ac089a41-4746-576e-b168-7a28213464ea
-- title:
--   Theorem 2(2): if $\mu<\frac1{1+c^*}$, equilibria exist and $\max\{\underline U,\bar U^M\}<\eta$
-- statement:
--   This is the **second statement of Theorem 2** (risk-dominant threshold above the mean strength: reputation is worthless).
--
--   Fix the cost $\kappa$ (continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$), the noise density $q$, the mean strength $\mu$, a commitment action $c^*\neq0$ and a family $P_\tau$ of strength densities indexed by $\tau$. For every $\eta>0$ there are $\bar\tau>0$ and a function $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\downarrow0$ such that the following holds. Let $\tau\in(0,\bar\tau)$ and let $\varsigma$ be a noise level with
--
--   1. Assumption 3 for $(q,P_\tau,\varsigma)$, $\operatorname{var}_{P_\tau}(\theta)=\tau$ (with $(\theta-\mu)^2P_\tau(\theta)$ integrable),
--   2. $0<\varsigma<\bar\varsigma(\tau)$, and $c^*\in c^*(0)$.
--
--   Consider the reputation game with long-run actions $C=\{0,c^*\}$, types $\{\omega_R,\omega_{c^*}\}$ and any prior $\mu_0(\omega_R)=p_0\in(0,1)$. If
--
--   $$
--   \mu<\frac{1}{1+c^*},
--   $$
--
--   then sequential equilibria and Markov perfect equilibria exist, and the rational regime's payoffs are uniformly small:
--
--   $$
--   \max\{\underline U,\ \bar U^M\}<\eta .
--   $$
--
--   Here $\underline U$ is the infimum of the rational type's payoffs over sequential equilibria and $\bar U^M$ the supremum over Markov perfect equilibria (discount factor $\delta=1$). This is half of Theorem 2: when the risk-dominant critical state $\frac1{1+c^*}$ of the commitment action lies above the mean strength and the prior is concentrated, no punishment policy keeps the regime alive, so building a reputation for harshness is worthless.
--
--   **Formalization Note** The hypotheses, quantifier order and encodings are exactly those of the platform statement of Theorem 2 (theorem_2), restricted to its second conclusion.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 2 (second statement), p. 22; proof pp. 36-37 ("Now consider the case where 1/(1+c*) > µ ... any per-period survival probability is bounded by τ/η², and so any payoff stream is bounded by p/(1−p) with p ≤ τ/η²")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_part2 (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by sorry
