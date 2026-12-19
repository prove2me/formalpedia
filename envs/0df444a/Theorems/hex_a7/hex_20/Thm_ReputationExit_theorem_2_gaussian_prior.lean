-- Prove2me | Theorems.hex_a7.hex_20.Thm_ReputationExit_theorem_2_gaussian_prior
-- name    : ReputationExit.theorem_2_gaussian_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:25:47.69876+00:00
-- url     : https://prove2.me/theorems/a720285f-b713-55d4-8a8b-e3a1eb1de93e
-- title:
--   Theorem 2 (reputation and regime survival) for normal strength distributions
-- statement:
--   This is Theorem 2 of Luo, *Reputation in the Shadow of Exit* (p. 22) for normally distributed regime strength. Its statement is the mission goal `ReputationExit.theorem_2` verbatim, with one added hypothesis: the strength distribution of variance $\tau$ is the normal law $P_\tau=\mathcal N(\mu,\tau)$.
--
--   The source: "For all $\eta>0$, there exists $\bar\tau>0$ and $\bar\varsigma(\tau)$ vanishing as $\tau\to0$, such that for $(F_\varepsilon,P_\theta)$ satisfying $\operatorname{var}(\theta)=\tau<\bar\tau$, and $\varsigma<\bar\varsigma(\tau)$, then (1) if $\frac1{1+c^*}<\mu$, $\underline U^M=V^*$ and $f(a^*(c^*))>1-\eta$; (2) if instead $\frac1{1+c^*}>\mu$, then $\max\{\underline U,\bar U^M\}<\eta$."
--
--   **Setting.** Fix the cost $\kappa$ (continuous, strictly increasing, $\kappa(0)=0$, $\kappa(\bar c)>1$), the noise density $q$, the mean strength $\mu$ and a commitment action $c^*\neq0$. Let $P_\tau$ be the normal density with mean $\mu$ and variance $\tau$ for every $\tau>0$.
--
--   **Statement.** For all $\eta>0$ there are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\to0$ such that the following holds. Take any $\tau\in(0,\bar\tau)$ and noise level $\varsigma\in(0,\bar\varsigma(\tau))$ at which Assumption 3 holds for $(q,P_\tau,\varsigma)$ and $c^*\in c^*(0)$. Then the reputation game with $C=\{0,c^*\}$, types $\{\omega_R,\omega_{c^*}\}$ and any prior $\mu_0(\omega_R)\in(0,1)$ satisfies:
--
--   1. if $\frac1{1+c^*}<\mu$: Markov perfect equilibria exist, $\underline U^M=V^*$, and every short-run reply $a^*(c^*)\in N(c^*)$ (there is one) has $f(a^*(c^*))>1-\eta$;
--   2. if $\frac1{1+c^*}>\mu$: sequential and Markov perfect equilibria exist and $\max\{\underline U,\bar U^M\}<\eta$.
--
--   The general goal is still open: its only open ingredient, the single crossing of the cutoff gain $\Phi(c^*,\cdot)$, needs regularity of the prior beyond Assumption 3. Normal priors supply that regularity, so for them the whole theorem is proved. By footnote 21, normal priors with normal noise also satisfy Assumption 3.
--
--   **Formalization Note** Apart from `hP`, the statement is character-for-character that of `ReputationExit.theorem_2`; see its description for the reading of the source.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22; proof in Appendix A, pp. 36-37

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open Filter MeasureTheory Set Topology ProbabilityTheory

/-- Luo, arXiv:2404.18884v8, Theorem 2, p. 22, for normal strength distributions `P τ = 𝒩(μ, τ)`: the statement of `theorem_2` with this one added hypothesis. -/
theorem theorem_2_gaussian_prior (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hP : ∀ τ > 0, P τ = gaussianPDFReal mu τ.toNNReal) :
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
