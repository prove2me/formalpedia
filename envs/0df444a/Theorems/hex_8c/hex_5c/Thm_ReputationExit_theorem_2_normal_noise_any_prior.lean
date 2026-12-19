-- Prove2me | Theorems.hex_8c.hex_5c.Thm_ReputationExit_theorem_2_normal_noise_any_prior
-- name    : ReputationExit.theorem_2_normal_noise_any_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:38:31.240152+00:00
-- url     : https://prove2.me/theorems/8c5c3018-cd84-5285-8cf0-5ce3b0c9872b
-- title:
--   Theorem 2 in full for normal noise and arbitrary priors
-- statement:
--   Theorem 2 of Luo, *Reputation in the Shadow of Exit* (Section 5.2, p. 22), in full, for standard normal noise and **arbitrary** priors.
--
--   **Setting.** This is the regime-change game of Section 5:
--
--   - punishment levels $c\in[0,\bar c]$ with continuous, strictly increasing cost $\kappa$, where $\kappa(0)=0$ and $\kappa(\bar c)>1$;
--   - regime types $\{\omega_R,\omega_{c^*}\}$, with $c^*\ne0$ in the commitment set $c^*(0)$ and commitment prior $p_0\in(0,1)$;
--   - strength $\theta$ with prior density $P_\tau$, mean $\mu$ and variance $\tau$;
--   - signals $x=\theta+\varsigma e$, where $e$ is standard normal with density
--   $$q(e)=\frac{1}{\sqrt{2\pi}}e^{-e^2/2}.$$
--
--   Write $U^M$ and $U$ for the regime's Markov and sequential equilibrium payoffs (discount factor $1$), $V^*$ for its Stackelberg payoff, and $f(a^*(c^*))$ for the survival probability against best responses to $c^*$.
--
--   **Statement.** For every $\eta>0$ there are $\bar\tau>0$ and $\bar\varsigma(\tau)\to0$ such that, whenever $\tau<\bar\tau$, $0<\varsigma<\bar\varsigma(\tau)$ and Assumption 3 holds:
--
--   1. if $\frac1{1+c^*}<\mu$, Markov equilibria exist, $U^M=V^*$, and every best response to $c^*$ gives $f(a^*(c^*))>1-\eta$;
--   2. if $\frac1{1+c^*}>\mu$, sequential and Markov equilibria exist and $\max\{U,U^M\}<\eta$.
--
--   Nothing is assumed about the priors beyond what the statement itself requires. Footnote 21 (p. 20) notes that the paper's assumptions nest normal–normal information structures. This result covers normal noise with any prior satisfying Assumption 3.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22; footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22, in full (both parts, including U^M = V^*), for standard normal noise and every family of priors (cf. footnote 21, p. 20: the assumptions nest normal-normal information structures). -/
theorem theorem_2_normal_noise_any_prior (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ,
          fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)⟩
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
