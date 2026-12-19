-- Prove2me | Theorems.hex_af.hex_90.Thm_ReputationExit_theorem_2_survival_and_failure_log_concave_noise
-- name    : ReputationExit.theorem_2_survival_and_failure_log_concave_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:51:28.919782+00:00
-- url     : https://prove2.me/theorems/af905efb-138d-5bad-9c4d-d109f9811021
-- title:
--   Theorem 2 (survival and failure parts) for log-concave noise and differentiable symmetric priors
-- statement:
--   Theorem 2 of Luo, *Reputation in the Shadow of Exit* (Section 5.2, p. 22), without its payoff identity $U^M=V^*$: the survival statement of part (1) and all of part (2), for every log-concave noise and every family of merely differentiable symmetric priors.
--
--   **Setting.** This is the regime-change game of Section 5. The cost $\kappa$ of punishment level $c\in[0,\bar c]$ is continuous and strictly increasing with $\kappa(0)=0$ and $\kappa(\bar c)>1$. The strength $\theta$ has prior density $P_\tau$ with mean $\mu\in(0,1)$ and variance $\tau$, and signals are $x=\theta+\varsigma e$ with noise density $q$. The regime has types $\{\omega_R,\omega_{c^*}\}$, where $c^*\ne0$ lies in the commitment set $c^*(0)$. For a prior $p_0\in(0,1)$ on the commitment type and discount factor $1$:
--
--   - $f(a^*(c^*))$ is the survival probability against the citizens' best response to $c^*$;
--   - $U$ is the regime's lower payoff over sequential equilibria;
--   - $U^M$ is its upper payoff over Markov equilibria.
--
--   **Hypotheses.**
--
--   1. Noise: $q$ is continuous with $0<q\le Q$, integrable with $\int q=1$, symmetric, differentiable with continuous derivative $|q'|\le Q'$, and log-concave in the form $q(u_2+d)q(u_1)\le q(u_1+d)q(u_2)$ for $u_1\le u_2$, $d\ge0$. Examples are the normal and logistic densities.
--   2. Priors: for every $\tau>0$, $P_\tau$ is differentiable, strictly positive, bounded, integrable with $\int P_\tau=1$, symmetric about $\mu$, and has finite variance $\tau$.
--
--   **Statement.** For every $\eta>0$ there are $\bar\tau>0$ and a function $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\downarrow0$ such that, whenever $\tau<\bar\tau$, $0<\varsigma<\bar\varsigma(\tau)$ and $p_0\in(0,1)$:
--
--   1. if $\frac1{1+c^*}<\mu$, the citizens have a best response to $c^*$ and every best response gives
--   $$f(a^*(c^*))>1-\eta;$$
--   2. if $\frac1{1+c^*}>\mu$, sequential and Markov equilibria exist and
--   $$\max\{U,U^M\}<\eta.$$
--
--   This isolates the part of Theorem 2 that follows from Assumption 3 alone. Log-concave noise supplies Assumption 3 for every such prior, so no regularity of the prior beyond differentiability is needed. The remaining claim, $U^M=V^*$ in part (1), additionally needs the uniqueness of the Markov equilibrium.
--
--   **Formalization Note.** The game is `⟨cmax, hcmax, kappa, mu, P τ, q⟩` with environment `G.toEnv ς {0, cstar}`; `E.surv π cs`, `E.lowerSeq cs 1 p0` and `E.upperMarkov cs 1 p0` are $f(a^*(c^*))$, $U$ and $U^M$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22; Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, Theorem 2, p. 22: the survival half of part (1), f(a*(c*)) > 1 - η, and all of part (2), max{U, U^M} < η, for log-concave C¹ noise and any family of differentiable, positive, bounded, symmetric priors P τ with variance τ. Assumption 3 is not assumed: it is derived from the noise. -/
theorem theorem_2_survival_and_failure_log_concave_noise (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℝ → ℝ)
    (hprior : ∀ τ > 0, Differentiable ℝ (P τ) ∧ (∀ θ, 0 < P τ θ) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable (P τ) ∧ ∫ θ, P τ θ = 1 ∧ ∀ x, P τ (mu + x) = P τ (mu - x)) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by sorry

end ReputationExit
