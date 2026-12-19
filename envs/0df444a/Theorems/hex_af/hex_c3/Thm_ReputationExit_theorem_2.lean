-- Prove2me | Theorems.hex_af.hex_c3.Thm_ReputationExit_theorem_2
-- name    : ReputationExit.theorem_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:27.5734+00:00
-- url     : https://prove2.me/theorems/afc3b441-46b5-5154-968c-ddb6fdf466cf
-- title:
--   Theorem 2 — risk-dominant threshold selects regime survival
-- statement:
--   Fix the cost $\kappa$ (continuous, strictly increasing, $\kappa(0)=0$, $\kappa(\bar c)>1$), the noise density $q$, the mean strength $\mu$, a commitment action $c^*\neq0$ and a family $P_\tau$ of strength densities indexed by $\tau$. For all $\eta>0$ there are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\to0$ such that for every $\tau\in(0,\bar\tau)$ and noise level $\varsigma$ with Assumption 3 for $(q,P_\tau,\varsigma)$, $\operatorname{var}_{P_\tau}(\theta)=\tau$, $0<\varsigma<\bar\varsigma(\tau)$ and $c^*\in c^*(0)$, the reputation game with $C=\{0,c^*\}$, types $\{\omega_R,\omega_{c^*}\}$ and any prior $\mu_0(\omega_R)\in(0,1)$ satisfies: (1) if $1/(1+c^*)<\mu$, Markov perfect equilibria exist, $\underline U^M=V^*$, and every short-run reply $a^*(c^*)\in N(c^*)$ (there is one) has $f(a^*(c^*))>1-\eta$; (2) if $1/(1+c^*)>\mu$, sequential and Markov perfect equilibria exist and $\max\{\underline U,\bar U^M\}<\eta$.
--
--   Differences from the source:
--   - reading: bars on tau-bar and varsigma-bar(tau) lost in the text layer → distinct tauBar and a positive vanishing function varsigmaBar; reason: rendered p. 22
--   - reading: quantifier order "for all eta there exist tau-bar, varsigma-bar(tau) such that for (F_eps, P_theta) with var = tau < tau-bar" → kappa, c-bar, F_eps, mu, c* and a variance-indexed family P_tau of strength densities are fixed before eta; tau-bar and varsigma-bar are chosen before the variance tau < tau-bar, the noise level and the prior; reason: the proof (pp. 36-37) begins "Fix some distribution P_theta", fixes the gap mu - 1/(1+c*), uses Chebyshev in tau and lets varsigma depend on tau; varsigma-bar is a function of tau alone, so the noise law and the strength distribution at each tau are fixed (uniformity over all noise laws fails by rescaling F_eps, and over all mean levels by letting mu approach 1/(1+c*))
--   - reading: f(a*(c*)) > 1 - eta for the short-run reply a*(c*) → N(c*) nonempty and every element has survival > 1 - eta; reason: Proposition 5 makes the reply essentially unique; profiles differing on null signals have the same survival
--   - encoding: Omega = {omega_R, omega_c*} and C = {0, c*} (footnote 18, p. 22) → the regime reputation environment with C = {0, c*}; reason: as stated before the theorem
--   - encoding: payoff extrema U, Ubar, U^M, Ubar^M (inf/sup of equilibrium payoffs) → sInf/sSup of the computed equilibrium payoff set, with nonemptiness asserted where a value is claimed; reason: payoffs lie in [0, B(1-xi)/xi] under the standing assumptions, so the extrema are honest once the set is nonempty
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
-- source:
--   arXiv:2404.18884v8, Theorem 2, p. 22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open Filter MeasureTheory Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 2, p. 22.  The cost `κ`, its bound `\bar c`, the noise
density `q`, the mean strength `μ`, the commitment action `c* ≠ 0` and a family `P τ` of strength
densities indexed by their variance `τ` are fixed (the proof on p. 36 "fixes some distribution
`P_θ`" and lets `ς` depend on `τ`); the thresholds `\bar τ`, `\bar ς(τ)` are chosen before the
variance `τ`, the noise level `ς` and the prior.  The reputation game has `C = {0, c*}` and types
`{ω_R, ω_{c*}}`. -/
theorem theorem_2 (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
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
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by sorry

end ReputationExit
