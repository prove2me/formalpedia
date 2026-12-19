-- Prove2me | Theorems.hex_a5.hex_65.Thm_ReputationExit_theorem_2_smooth_noise
-- name    : ReputationExit.theorem_2_smooth_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:33:05.239672+00:00
-- url     : https://prove2.me/theorems/a5656d01-51bf-57a3-8a21-49e19df40c8f
-- title:
--   Theorem 2 in full for regular noise and arbitrary priors
-- statement:
--   Theorem 2 of Luo, *Reputation in the Shadow of Exit* (Section 5.2, p. 22), in full, for regular noise and arbitrary priors.
--
--   **Setting.** This is the regime-change game of Section 5. The regime has types $\{\omega_R,\omega_{c^*}\}$, where $c^*\ne0$ lies in $c^*(0)$, and the prior on the commitment type is $p_0\in(0,1)$. The strength $\theta$ has prior $P_\tau$ with mean $\mu$ and variance $\tau$. Signals are $x=\theta+\varsigma e$ with noise density $q$. Payoffs are undiscounted (discount factor $1$). Write:
--
--   - $U^M$ and $U$ for the regime's Markov and sequential equilibrium payoffs;
--   - $V^*$ for its Stackelberg payoff;
--   - $f(a^*(c^*))$ for the survival probability against best responses to $c^*$.
--
--   **Hypothesis on the noise.** $q$ is differentiable with
--   $$q(w)(1+w^2)^2\le A,\qquad |q'(w)|(1+w^2)^2\le A\qquad\text{for all } w .$$
--   Normal and logistic noise qualify. Nothing is assumed about the priors.
--
--   **Statement.** For every $\eta>0$ there are $\bar\tau>0$ and $\bar\varsigma(\tau)\to0$ such that, whenever $\tau<\bar\tau$, $0<\varsigma<\bar\varsigma(\tau)$ and Assumption 3 holds:
--
--   1. if $\frac1{1+c^*}<\mu$, Markov equilibria exist, $U^M=V^*$ (the lower Markov payoff equals the upper Stackelberg payoff), and every best response to $c^*$ has $f(a^*(c^*))>1-\eta$;
--   2. if $\frac1{1+c^*}>\mu$, sequential and Markov equilibria exist and $\max\{U,U^M\}<\eta$.
--
--   The platform's open goal `theorem_2` is this statement without the noise hypothesis. Its only open leaf, `theorem_2_markov_crossing`, is closed for such noise by a companion theorem. Hence the remaining gap in Theorem 2 concerns only irregular noise.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22; proof in the Appendix, pp. 36-37

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22, in full (parts (1) and (2), including U^M = V^*), for every family of priors when the noise density q and its derivative decay like |w|^(-4). -/
theorem theorem_2_smooth_noise (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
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
