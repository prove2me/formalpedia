-- Prove2me | Theorems.hex_4c.hex_6f.Thm_ReputationExit_theorem_2_gaussian_noise
-- name    : ReputationExit.theorem_2_gaussian_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:33:31.959018+00:00
-- url     : https://prove2.me/theorems/4c6fcf28-31ba-59fc-ae32-7c6d8884c57a
-- title:
--   Theorem 2 for normal noise and $C^1$ symmetric strength densities (no Assumption 3 needed)
-- statement:
--   Theorem 2 of the paper holds for normal noise and every family of smooth, symmetric strength densities, not only normal ones, without having to verify Assumption 3 (Luo, *Reputation in the Shadow of Exit*, Theorem 2, p. 22; Assumption 3 and footnote 21, p. 20).
--
--   **Setting.** This is the regime-change game of Section 5. The regime chooses a punishment level $c\in[0,\bar c]$ at cost $\kappa(c)$, where $\kappa$ is continuous and strictly increasing with $\kappa(0)=0$ and $\kappa(\bar c)>1$. The strength $\theta$ is drawn each period from a density $P_\tau$ with mean $\mu\in(0,1)$ and variance $\tau$. Dissidents observe $x=\theta+\varsigma e$ with standard normal noise
--   $$
--   q(e)=\frac{1}{\sqrt{2\pi}}\,e^{-e^2/2}.
--   $$
--   Fix a commitment level $c^*\neq0$ and consider the game with commitment types $\Omega=\{\omega_R,\omega_{c^*}\}$ and action set $C=\{0,c^*\}$.
--
--   **Hypotheses on the densities.** For every $\tau>0$:
--
--   1. $P_\tau$ is $C^1$ with bounded derivative, and $P_\tau\big(\frac1{1+c^*}\big)>0$;
--   2. $P_\tau$ is strictly positive, bounded, integrable, and $\int P_\tau=1$;
--   3. $P_\tau(\mu+x)=P_\tau(\mu-x)$ for all $x$.
--
--   **Statement.** For every $\eta>0$ there are $\bar\tau>0$ and a function $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\to0^+$ such that the following holds. Let $\tau\in(0,\bar\tau)$ with $\operatorname{var}(\theta)=\tau$ (and finite second moment), let $0<\varsigma<\bar\varsigma(\tau)$, suppose $c^*\in c^*(0)$, and let the prior on the rational type be $p_0\in(0,1)$. Then:
--
--   1. If $\frac1{1+c^*}<\mu$: Markov equilibria exist, the lowest Markov payoff equals the Stackelberg payoff $V^*$, and against the commitment action the regime survives with probability above $1-\eta$.
--   2. If $\mu<\frac1{1+c^*}$: sequential and Markov equilibria exist, and both the lowest sequential payoff and the highest Markov payoff are below $\eta$.
--
--   This is Theorem 2 with Assumption 3 removed and with the normal-normal structure of footnote 21 relaxed to normal noise alone.
--
--   **Formalization Note.** The game at $(\tau,\varsigma)$ is `⟨cmax, hcmax, kappa, mu, P τ, q⟩` with $q$ written as `Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)`, and `cstarZero` is the set $c^*(0)$ of limits of optimal commitments (p. 21). `E` is the reputation environment with $C=\{0,c^*\}$. `markovPayoffs`, `lowerMarkov`, `upperMarkov`, `seqPayoffs`, `lowerSeq` and `upperStackelberg` are the Markov and sequential payoff sets and bounds at discount factor $1$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 2, p. 22; Assumption 3 and footnote 21, p. 20; definition of c*(0), p. 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open Filter MeasureTheory Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 2, p. 22, for standard normal noise q(e) = exp(-e²/2)/√(2π) and strength densities P τ that are C¹ with bounded derivative, positive, bounded, integrable with integral 1 and symmetric about mu ∈ (0,1): the statement of theorem_2 with Assumption 3 removed, since it holds automatically (Assumption 3 and footnote 21, p. 20). The strength densities need not be normal. -/
theorem theorem_2_gaussian_noise (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ContDiff ℝ 1 (P τ) ∧ (∃ M : ℝ, ∀ x, |deriv (P τ) x| ≤ M) ∧
      0 < P τ (1 / (1 + cstar)))
    (hprior : ∀ τ > 0, (∀ θ, 0 < P τ θ) ∧ BddAbove (Set.range (P τ)) ∧ Integrable (P τ) ∧
      ∫ θ, P τ θ = 1 ∧ ∀ x, P τ (mu + x) = P τ (mu - x)) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, P τ, fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)⟩
        Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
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
