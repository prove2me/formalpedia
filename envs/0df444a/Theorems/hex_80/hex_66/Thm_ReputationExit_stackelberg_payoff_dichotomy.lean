-- Prove2me | Theorems.hex_80.hex_66.Thm_ReputationExit_stackelberg_payoff_dichotomy
-- name    : ReputationExit.stackelberg_payoff_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:25:21.73077+00:00
-- url     : https://prove2.me/theorems/8066739a-b42d-53ac-ba78-6ac67c715d85
-- title:
--   The regime's Stackelberg payoff explodes with affordable deterrence at the mean and vanishes without it (general priors)
-- statement:
--   This formalizes the "stark difference" in the regime's Stackelberg payoff that Luo, *Reputation in the Shadow of Exit*, draws from Theorem 2 (Section 5.2, p. 22). It is stated in the generality of Theorem 2: any family of strength distributions indexed by their variance.
--
--   **Setting.** Fix $\bar c>0$, a noise density $q$, a mean strength $\mu$, and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$ and $\kappa(\bar c)>1$. Let $(P_\tau)_{\tau>0}$ be a family of prior densities. For each $\tau>0$, assume:
--
--   1. Assumption 3 (Informational Regularity, p. 20) holds for $(P_\tau,q)$ at every noise level $\varsigma\in(0,\varsigma_1(\tau))$, for some $\varsigma_1(\tau)>0$;
--   2. $P_\tau$ has finite variance, equal to $\tau$.
--
--   In the $\varsigma$-game with action set $[0,\bar c]$ and $\delta=1$, the regime's lower Stackelberg payoff is
--
--   $$
--   V^*_\tau(\varsigma)=\sup_{c\in[0,\bar c]}\ \inf_{\pi\in N(c)}\frac{f(\pi)\,(1-\kappa(c))}{1-f(\pi)} .
--   $$
--
--   **Statement.**
--
--   1. **Affordable deterrence.** Suppose some $c_1\in[0,\bar c]$ has $\frac1{1+c_1}<\mu$ and $\kappa(c_1)<1$. Then for every $M$ there is $\bar\tau>0$ such that, for every $\tau\in(0,\bar\tau)$, there is $\varsigma_0>0$ with
--   $$
--   V^*_\tau(\varsigma)>M\qquad\text{for all }\varsigma\in(0,\varsigma_0).
--   $$
--   2. **No affordable deterrence.** Suppose instead that every $c\in[0,\bar c]$ with $\frac1{1+c}\le\mu$ has $\kappa(c)\ge1$. Then for every $\varepsilon>0$ there is $\bar\tau>0$ such that, for every $\tau\in(0,\bar\tau)$, there is $\varsigma_0>0$ with
--   $$
--   V^*_\tau(\varsigma)<\varepsilon\qquad\text{for all }\varsigma\in(0,\varsigma_0).
--   $$
--
--   So the commitment payoff explodes when deterrence at the risk-dominant level is affordable on average, and vanishes when it is not. This is the payoff counterpart of the two cases of Theorem 2, and the thresholds $\bar\tau$ do not depend on the family $P_\tau$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 22 (discussion of Theorem 2: stark difference in the Stackelberg payoff); Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 22 ("Theorem 2 highlights a stark difference between the regime's Stackelberg payoff depending on where their average regime strength [lies]"), for any family of priors `P τ` with variance τ satisfying Assumption 3 (p. 20) at small noise: as τ and then ς vanish, the regime's lower Stackelberg payoff (δ = 1) becomes arbitrarily large if some affordable action deters at the mean, and arbitrarily small if none does. -/
theorem stackelberg_payoff_dichotomy (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0,
      (∃ ς1 > 0, ∀ ς ∈ Set.Ioo 0 ς1,
        (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).Assumption3 ς) ∧
      Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) ∧
      (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).variance = τ) :
    ((∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) →
      ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
    ((∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) →
      ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by sorry

end ReputationExit
