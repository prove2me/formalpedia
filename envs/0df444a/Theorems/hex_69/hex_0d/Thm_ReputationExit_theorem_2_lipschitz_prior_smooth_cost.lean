-- Prove2me | Theorems.hex_69.hex_0d.Thm_ReputationExit_theorem_2_lipschitz_prior_smooth_cost
-- name    : ReputationExit.theorem_2_lipschitz_prior_smooth_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:19:44.84316+00:00
-- url     : https://prove2.me/theorems/690df421-ec30-5643-9694-0288301f6d5d
-- title:
--   Theorem 2 for Lipschitz strength densities without $c^*\neq0$, assuming $\kappa'(0)=0$
-- statement:
--   This is Theorem 2 of Luo, *Reputation in the Shadow of Exit* (p. 22) for regular strength densities, without the standing assumption $c^*\neq0$. On p. 22 the source says: "I also assume by fiat that $c^*\neq0$ ... This assumption can be derived by putting mild regularity conditions on $\kappa$, for example that $\kappa'(0)=0$."
--
--   **Setting.** Fix the cost $\kappa$: continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$, and
--   $$\kappa'(0)=0.$$
--   Fix also the noise density $q$, the mean strength $\mu$, any real $c^*$, and a family of strength densities $(P_\tau)_{\tau>0}$ such that for every $\tau>0$:
--
--   1. $P_\tau$ is Lipschitz, and $\log P_\tau$ is strictly differentiable at $\frac1{1+c^*}$;
--   2. Assumption 3 holds for $(q,P_\tau,\varsigma)$ at every noise level $\varsigma$ in some interval $(0,\varsigma_1(\tau))$.
--
--   **Statement.** For all $\eta>0$ there are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\to0$ such that the following holds. Take any $\tau\in(0,\bar\tau)$ and $\varsigma\in(0,\bar\varsigma(\tau))$ such that Assumption 3 holds at $\varsigma$, $(\theta-\mu)^2P_\tau$ is integrable, $\operatorname{var}(\theta)=\tau$, and $c^*\in c^*(0)$. Then the reputation game with $C=\{0,c^*\}$, types $\{\omega_R,\omega_{c^*}\}$ and any prior $\mu_0(\omega_R)\in(0,1)$ satisfies:
--
--   1. if $\frac1{1+c^*}<\mu$: Markov perfect equilibria exist, $\underline U^M=V^*$, and every $a^*(c^*)\in N(c^*)$ (there is one) has $f(a^*(c^*))>1-\eta$;
--   2. if $\frac1{1+c^*}>\mu$: sequential and Markov perfect equilibria exist and $\max\{\underline U,\bar U^M\}<\eta$.
--
--   Under $\kappa'(0)=0$, the value $c^*=0$ never lies in $c^*(0)$, so no separate assumption $c^*\neq0$ is needed.
--
--   **Formalization Note** Compared with the goal `ReputationExit.theorem_2`, the hypothesis `hcstar : cstar ≠ 0` is replaced by `hκ'`, `hreg` and `hA3all`; the conclusion is unchanged.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2 and footnote 22, p. 22; proof pp. 36-37

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open Filter MeasureTheory Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 2, p. 22, for Lipschitz strength densities, with the assumption `c* ≠ 0` (imposed "by fiat" on p. 22) replaced by `κ'(0) = 0` as footnote 22 suggests, together with Assumption 3 at all small noise levels for each prior. -/
theorem theorem_2_lipschitz_prior_smooth_cost (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ∃ Lp b : ℝ,
      (∀ s t, |P τ s - P τ t| ≤ Lp * |s - t|) ∧
      HasStrictDerivAt (fun θ => Real.log (P τ θ)) b (1 / (1 + cstar)))
    (hA3all : ∀ τ > 0, ∃ ς1 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς1,
      (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).Assumption3 ς) :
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
