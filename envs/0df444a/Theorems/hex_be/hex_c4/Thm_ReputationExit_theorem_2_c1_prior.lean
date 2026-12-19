-- Prove2me | Theorems.hex_be.hex_c4.Thm_ReputationExit_theorem_2_c1_prior
-- name    : ReputationExit.theorem_2_c1_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:22:31.970734+00:00
-- url     : https://prove2.me/theorems/bec41f32-49db-526f-833a-3778d48416ee
-- title:
--   Theorem 2 (reputation and regime survival) for $C^1$ strength densities
-- statement:
--   This is Theorem 2 of Luo, *Reputation in the Shadow of Exit* (p. 22) for continuously differentiable strength densities. Its statement is the mission goal `ReputationExit.theorem_2` verbatim, with one added hypothesis on the prior densities.
--
--   **Setting.** Fix the cost $\kappa$ (continuous, strictly increasing, $\kappa(0)=0$, $\kappa(\bar c)>1$), the noise density $q$, the mean strength $\mu$ and a commitment action $c^*\neq0$. For a family of strength densities $(P_\tau)_{\tau>0}$, assume for every $\tau>0$:
--
--   1. $P_\tau$ is $C^1$ on $\mathbb R$ with bounded derivative;
--   2. $P_\tau\big(\frac1{1+c^*}\big)>0$.
--
--   **Statement.** For all $\eta>0$ there are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\to0$ such that the following holds. Take any $\tau\in(0,\bar\tau)$ and $\varsigma\in(0,\bar\varsigma(\tau))$ such that Assumption 3 holds at $\varsigma$, $(\theta-\mu)^2P_\tau$ is integrable, $\operatorname{var}(\theta)=\tau$, and $c^*\in c^*(0)$. Then the reputation game with $C=\{0,c^*\}$, types $\{\omega_R,\omega_{c^*}\}$ and any prior $\mu_0(\omega_R)\in(0,1)$ satisfies:
--
--   1. if $\frac1{1+c^*}<\mu$: Markov perfect equilibria exist, $\underline U^M=V^*$, and every $a^*(c^*)\in N(c^*)$ (there is one) has $f(a^*(c^*))>1-\eta$;
--   2. if $\frac1{1+c^*}>\mu$: sequential and Markov perfect equilibria exist and $\max\{\underline U,\bar U^M\}<\eta$.
--
--   These conditions hold for essentially every smooth prior used in practice, such as normal, logistic and Student-$t$ densities.
--
--   **Formalization Note** Apart from `hreg`, the statement is character-for-character that of `ReputationExit.theorem_2`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22; proof in Appendix A, pp. 36-37

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open Filter MeasureTheory Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 2, p. 22, for strength densities that are `C¹` with bounded derivative and positive at the critical state `1/(1+c*)`: the statement of `theorem_2` with this one added hypothesis. -/
theorem theorem_2_c1_prior (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ContDiff ℝ 1 (P τ) ∧ (∃ M : ℝ, ∀ x, |deriv (P τ) x| ≤ M) ∧
      0 < P τ (1 / (1 + cstar))) :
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
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by sorry

end ReputationExit
